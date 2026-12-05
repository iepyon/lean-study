/-! # 第12章 解答例 -/

namespace Solution.Ch12

abbrev UserId := Nat

inductive Status where
  | approved
  | waitlisted
  deriving Repr, DecidableEq

structure Roster where
  capacity : Nat
  status : UserId → Option Status
  approvedCount : Nat

inductive Cmd where
  | apply (u : UserId)
  | cancel (u : UserId)
  deriving Repr

inductive DomainEvent where
  | approved (u : UserId)
  | waitlisted (u : UserId)
  | cancelled (u : UserId)
  deriving Repr, DecidableEq

def update (f : UserId → Option Status) (u : UserId) (v : Option Status) :
    UserId → Option Status :=
  fun x => if x = u then v else f x

def Roster.handle (r : Roster) : Cmd → Roster × List DomainEvent
  | .apply u =>
    match r.status u with
    | some _ => (r, [])
    | none =>
      if r.approvedCount < r.capacity then
        ({ r with status := update r.status u (some .approved),
                  approvedCount := r.approvedCount + 1 }, [.approved u])
      else
        ({ r with status := update r.status u (some .waitlisted) }, [.waitlisted u])
  | .cancel u =>
    if r.status u = some .approved ∧ 0 < r.approvedCount then
      ({ r with status := update r.status u none,
                approvedCount := r.approvedCount - 1 }, [.cancelled u])
    else
      (r, [])

abbrev Roster.Inv (r : Roster) : Prop := r.approvedCount ≤ r.capacity

theorem handle_inv (r : Roster) (c : Cmd) (h : r.Inv) : (r.handle c).1.Inv := by
  cases c with
  | apply u =>
    simp only [Roster.handle]
    split
    · exact h
    · split
      · next hc => show r.approvedCount + 1 ≤ r.capacity; omega
      · exact h
  | cancel u =>
    simp only [Roster.handle]
    split
    · show r.approvedCount - 1 ≤ r.capacity; omega
    · exact h

def delta : DomainEvent → Int
  | .approved _ => 1
  | .waitlisted _ => 0
  | .cancelled _ => -1

def net : List DomainEvent → Int
  | [] => 0
  | e :: es => delta e + net es

theorem net_append (es fs : List DomainEvent) : net (es ++ fs) = net es + net fs := by
  induction es with
  | nil => simp [net]
  | cons e es ih =>
    simp only [List.cons_append, net, ih]
    omega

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
  view : Int
  pending : List DomainEvent

def System.command (s : System) (c : Cmd) : System :=
  { roster := (s.roster.handle c).1
    view := s.view
    pending := s.pending ++ (s.roster.handle c).2 }

def System.deliver (s : System) : System :=
  match s.pending with
  | [] => s
  | e :: es => { s with view := s.view + delta e, pending := es }

def System.Consistent (s : System) : Prop :=
  s.view + net s.pending = s.roster.approvedCount

theorem command_consistent (s : System) (c : Cmd) (h : s.Consistent) :
    (s.command c).Consistent := by
  have h1 := handle_net s.roster c
  have h2 := net_append s.pending (s.roster.handle c).2
  simp only [System.Consistent, System.command] at *
  omega

theorem deliver_consistent (s : System) (h : s.Consistent) : s.deliver.Consistent := by
  unfold System.deliver
  split
  · exact h
  · next e es hp =>
    simp only [System.Consistent] at *
    rw [hp, net] at h
    omega

inductive Step where
  | cmd (c : Cmd)
  | deliver

def System.step (s : System) : Step → System
  | .cmd c => s.command c
  | .deliver => s.deliver

def System.run (s : System) : List Step → System
  | [] => s
  | st :: sts => (s.step st).run sts

theorem run_consistent (s : System) (sts : List Step) (h : s.Consistent) :
    (s.run sts).Consistent := by
  induction sts generalizing s with
  | nil => exact h
  | cons st sts ih =>
    apply ih
    cases st with
    | cmd c => exact command_consistent s c h
    | deliver => exact deliver_consistent s h

theorem drained_view (s : System) (h : s.Consistent) (hp : s.pending = []) :
    s.view = s.roster.approvedCount := by
  simp only [System.Consistent, hp, net] at h
  omega

def System.deliverN (s : System) : Nat → System
  | 0 => s
  | n + 1 => s.deliver.deliverN n

def System.drain (s : System) : System := s.deliverN s.pending.length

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

theorem eventually_consistent (s : System) (h : s.Consistent) :
    s.drain.view = s.drain.roster.approvedCount :=
  drained_view s.drain
    (deliverN_consistent s _ h)
    (deliverN_empty _ s (Nat.le_refl _))

structure Msg where
  id : Nat
  event : DomainEvent
  deriving Repr, DecidableEq

structure View where
  count : Int
  seen : List Nat
  deriving Repr, DecidableEq

def View.receiveNaive (v : View) (m : Msg) : View :=
  { v with count := v.count + delta m.event }

def View.receive (v : View) (m : Msg) : View :=
  if m.id ∈ v.seen then v
  else { count := v.count + delta m.event, seen := m.id :: v.seen }

example : (View.receiveNaive (View.receiveNaive ⟨0, []⟩ ⟨1, .approved 7⟩) ⟨1, .approved 7⟩)
    ≠ View.receiveNaive ⟨0, []⟩ ⟨1, .approved 7⟩ := by decide

theorem receive_idem (v : View) (m : Msg) : (v.receive m).receive m = v.receive m := by
  by_cases h : m.id ∈ v.seen
  · simp [View.receive, h]
  · simp [View.receive, h]

theorem receive_seen (v : View) (m : Msg) (h : m.id ∈ v.seen) : v.receive m = v := by
  simp [View.receive, h]

end Solution.Ch12
