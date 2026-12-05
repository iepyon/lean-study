/-!
# 第14章 結果整合性：イベント参加申込と読み取りモデル

DDD では、集約をまたぐ整合性をドメインイベントで **後から** 揃えることが多い（結果整合性）。
この章では、よくある「イベント参加申込」を題材に、次の3つを証明する。

1. **書き込み側の不変条件**: 承認数は常に定員以下（第12章と同じ手法）
2. **途中でも崩れない対応関係**: 読み取りモデルの参加人数は、未配信のイベントを足せば
   書き込み側と一致する。全部配信し終えたら、ずれはゼロになる
3. **冪等性**: メッセージ基盤は「少なくとも1回」届けるので、同じメッセージが2回届いても
   読み取りモデルの人数は二重に数えない

「いつか必ず揃う」（活性）をそのまま証明するのは難しい。ここでは
「未配信のものを全部届けたら揃う」という、有限の操作列についての定理に言い換える。
-/

namespace Ch14

/-! ## モデル（書き込み側）

まず登場するものを定義する。新しい書き方には説明を付けた。 -/

-- ユーザー ID は自然数で表す。abbrev で「UserId」という読みやすい別名を付ける
abbrev UserId := Nat

inductive Status where
  | approved     -- 承認
  | waitlisted   -- キャンセル待ち
  deriving Repr, DecidableEq

/-- 書き込み側の集約: 参加者名簿 -/
structure Roster where
  capacity : Nat                       -- 定員
  status : UserId → Option Status      -- 各ユーザーの申込状態 (none = 未申込)
  -- ↑ 「ユーザー ID を渡すと状態を返す関数」を、辞書（Map）の代わりに使っている
  approvedCount : Nat                  -- 承認数

inductive Cmd where
  | apply (u : UserId)    -- 参加申込
  | cancel (u : UserId)   -- 参加取消
  deriving Repr

/-- 集約が発行するドメインイベント -/
inductive DomainEvent where
  | approved (u : UserId)
  | waitlisted (u : UserId)
  | cancelled (u : UserId)
  deriving Repr, DecidableEq

/-- 関数 f の u の値だけを v に差し替える -/
def update (f : UserId → Option Status) (u : UserId) (v : Option Status) :
    UserId → Option Status :=
  fun x => if x = u then v else f x

/-- コマンドを処理し、新しい状態と発行したイベントを返す。
`Roster × List DomainEvent` は「Roster と イベントのリスト の組」という型。
組は `(a, b)` で作り、`.1` で1つ目、`.2` で2つ目を取り出す -/
def Roster.handle (r : Roster) : Cmd → Roster × List DomainEvent
  | .apply u =>
    match r.status u with
    | some _ => (r, [])                -- 二重申込は拒否
    | none =>
      if r.approvedCount < r.capacity then
        ({ r with status := update r.status u (some .approved),
                  approvedCount := r.approvedCount + 1 }, [.approved u])
      else
        ({ r with status := update r.status u (some .waitlisted) }, [.waitlisted u])
  | .cancel u =>
    -- `0 < approvedCount` は本来「状態と承認数の対応」という別の不変条件から導ける。
    -- ここでは話を簡単にするため、条件として明示しておく
    if r.status u = some .approved ∧ 0 < r.approvedCount then
      ({ r with status := update r.status u none,
                approvedCount := r.approvedCount - 1 }, [.cancelled u])
    else
      (r, [])

/-! ## 1. 書き込み側の不変条件 -/

abbrev Roster.Inv (r : Roster) : Prop := r.approvedCount ≤ r.capacity

/-- 演習14-1: どのコマンドも定員の不変条件を保つ
(ヒント: `cases c`、`simp only [Roster.handle]`、`split` を重ねる。
承認した場合は `show r.approvedCount + 1 ≤ r.capacity` として omega) -/
theorem handle_inv (r : Roster) (c : Cmd) (h : r.Inv) : (r.handle c).1.Inv := by
  sorry

/-! ## 2. 読み取りモデルとの対応関係

システム全体を「書き込み側」「読み取りモデル（参加人数）」「未配信のイベント」の3つで表す。
- `command`: 集約がコマンドを処理し、発行したイベントを未配信キューの末尾に積む
- `deliver`: キューの先頭のイベントを1つ読み取りモデルに反映する

2つは任意の順番・任意の回数で起きる。 -/

/-- イベントが参加人数に与える増減 -/
def delta : DomainEvent → Int
  | .approved _ => 1
  | .waitlisted _ => 0
  | .cancelled _ => -1

/-- イベント列が参加人数に与える増減の合計 -/
def net : List DomainEvent → Int
  | [] => 0
  | e :: es => delta e + net es

/-- 演習14-2: 増減の合計は、連結したリストでは足し算になる -/
theorem net_append (es fs : List DomainEvent) : net (es ++ fs) = net es + net fs := by
  sorry

/-- 集約の承認数の変化は、発行したイベントの増減と一致する (証明済み)
`(... : Int)` は自然数を整数に変換する書き方。減ることもあるので、整数で比べる -/
theorem handle_net (r : Roster) (c : Cmd) :
    ((r.handle c).1.approvedCount : Int) = r.approvedCount + net (r.handle c).2 := by
  cases c with
  | apply u =>
    simp only [Roster.handle]
    split
    · simp [net]
    · split <;> simp [net, delta]
  | cancel u =>
    simp only [Roster.handle]
    split
    · next h => simp [net, delta]; omega
    · simp [net]

structure System where
  roster : Roster
  view : Int                    -- 読み取りモデルの参加人数
  pending : List DomainEvent    -- 未配信のイベント

def System.command (s : System) (c : Cmd) : System :=
  { roster := (s.roster.handle c).1
    view := s.view
    pending := s.pending ++ (s.roster.handle c).2 }

def System.deliver (s : System) : System :=
  match s.pending with
  | [] => s
  | e :: es => { s with view := s.view + delta e, pending := es }

/-- 途中でも成り立つ対応関係: 読み取りモデル + 未配信の増減 = 書き込み側 -/
def System.Consistent (s : System) : Prop :=
  s.view + net s.pending = s.roster.approvedCount

/-- コマンドは対応関係を保つ (証明済み。handle_net と net_append を使っている) -/
theorem command_consistent (s : System) (c : Cmd) (h : s.Consistent) :
    (s.command c).Consistent := by
  have h1 := handle_net s.roster c                      -- 承認数の変化 = 発行イベントの増減
  have h2 := net_append s.pending (s.roster.handle c).2  -- キューの末尾に足すと増減も足し算
  simp only [System.Consistent, System.command] at *     -- 定義を展開（at * は「仮定もすべて」）
  omega                                                  -- あとは足し算の整理

/-- 演習14-3: 配信も対応関係を保つ
(ヒント: `unfold System.deliver` のあと `split`。
2つ目の場合は `next e es hp =>` で名前を付け、`rw [hp, net] at h` してから omega) -/
theorem deliver_consistent (s : System) (h : s.Consistent) : s.deliver.Consistent := by
  sorry

inductive Step where
  | cmd (c : Cmd)
  | deliver

def System.step (s : System) : Step → System
  | .cmd c => s.command c
  | .deliver => s.deliver

def System.run (s : System) : List Step → System
  | [] => s
  | st :: sts => (s.step st).run sts

/-- 演習14-4: コマンドと配信がどんな順番で混ざっても、対応関係は崩れない -/
theorem run_consistent (s : System) (sts : List Step) (h : s.Consistent) :
    (s.run sts).Consistent := by
  sorry

/-! ### 全部配信したら揃う

ここが「結果整合性」の定理。`drain` は未配信のイベントを全部配信する。 -/

def System.deliverN (s : System) : Nat → System
  | 0 => s
  | n + 1 => s.deliver.deliverN n

def System.drain (s : System) : System := s.deliverN s.pending.length

theorem drained_view (s : System) (h : s.Consistent) (hp : s.pending = []) :
    s.view = s.roster.approvedCount := by
  simp only [System.Consistent, hp, net] at h
  omega

theorem deliver_length (s : System) : s.deliver.pending.length = s.pending.length - 1 := by
  unfold System.deliver
  split
  · next hp => simp [hp]
  · next e es hp => simp [hp]

theorem deliverN_consistent (s : System) (n : Nat) (h : s.Consistent) :
    (s.deliverN n).Consistent := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih s.deliver (deliver_consistent s h)

theorem deliverN_empty (n : Nat) (s : System) (hn : s.pending.length ≤ n) :
    (s.deliverN n).pending = [] := by
  induction n generalizing s with
  | zero =>
    show s.pending = []
    exact List.eq_nil_of_length_eq_zero (by omega)
  | succ n ih =>
    apply ih
    rw [deliver_length]
    omega

/-- 対応関係が成り立っていれば、全部配信し終えた時点で読み取りモデルは書き込み側と一致する -/
theorem eventually_consistent (s : System) (h : s.Consistent) :
    s.drain.view = s.drain.roster.approvedCount :=
  drained_view s.drain
    (deliverN_consistent s _ h)
    (deliverN_empty _ s (Nat.le_refl _))

/-! ## 3. 冪等性：同じメッセージが2回届いても大丈夫

メッセージに ID を付け、読み取りモデルは処理済みの ID を覚えておく。 -/

structure Msg where
  id : Nat
  event : DomainEvent
  deriving Repr, DecidableEq

structure View where
  count : Int
  seen : List Nat     -- 処理済みのメッセージ ID
  deriving Repr, DecidableEq

/-- 素朴な実装: 届いたら必ず数える -/
def View.receiveNaive (v : View) (m : Msg) : View :=
  { v with count := v.count + delta m.event }

/-- 冪等な実装: 処理済みの ID なら無視する -/
def View.receive (v : View) (m : Msg) : View :=
  if m.id ∈ v.seen then v
  else { count := v.count + delta m.event, seen := m.id :: v.seen }

/-- 素朴な実装では、同じメッセージが2回届くと二重に数える (反例を decide で示す) -/
example : (View.receiveNaive (View.receiveNaive ⟨0, []⟩ ⟨1, .approved 7⟩) ⟨1, .approved 7⟩)
    ≠ View.receiveNaive ⟨0, []⟩ ⟨1, .approved 7⟩ := by decide

/-- 演習14-5: 冪等な実装では、2回受け取っても1回と同じ
(ヒント: `by_cases h : m.id ∈ v.seen` で場合分けし、それぞれ `simp [View.receive, h]`) -/
theorem receive_idem (v : View) (m : Msg) : (v.receive m).receive m = v.receive m := by
  sorry

/-- 演習14-6: 処理済みのメッセージは何も変えない -/
theorem receive_seen (v : View) (m : Msg) (h : m.id ∈ v.seen) : v.receive m = v := by
  sorry

/-! ## 考えてみよう

- `cancel` の条件から `0 < r.approvedCount` を外すと、どの定理が壊れるか。
  外しても成り立つようにするには、どんな不変条件を足せばよいか
- キャンセルが出たとき、キャンセル待ちの先頭を繰り上げる処理を足すと、
  発行するイベントと `delta` はどう変わるか
- イベントの配信順が入れ替わる（キューではなく集合で届く）場合、`Consistent` はまだ成り立つか
-/

end Ch14
