import Detour.Grid

namespace VeryFaulty.Detour
open Source
variable {d r : ℕ}

inductive Node (d r : ℕ)
  | base : ℕ → Node d r
  | enter : Group d × Fin r → ℕ → Node d r
  | leave : Group d × Fin r → ℕ → Node d r
  | grid : Point → Node d r
  deriving DecidableEq

open Node
def entry (a : Job d r) := 4*M d r + K r - w a
def exitTime (b : Job d r) := K r - w b

/-- Natural coordinates for the four disjoint regions. The finite graph
is induced on the explicitly counted boxes in Size.lean. -/
inductive Arc : Node d r → Node d r → Prop
  | main (i : ℕ) : Arc (base i) (base (i+1))
  | take (u : Job d r) : Arc (base (rank u)) (enter (row u) (slot u))
  | grow (x : Group d × Fin r) (i : ℕ) : Arc (enter x i) (enter x (i+1))
  | into (a : Job d r) : Arc (enter (row a) (entry a)) (grid (start a))
  | hop (p : Point) (b : ℕ) : 0 < b → Arc (grid p) (grid (go p b 1))
  | out (b : Job d r) : Arc (grid (loc b (K r))) (leave (col b) (exitTime b))
  | rise (x : Group d × Fin r) (i : ℕ) : Arc (leave x i) (leave x (i+1))
  | back (v : Job d r) : Arc (leave (col v) (K r+slot v)) (base (rank v+1))

noncomputable def gate (z : Job d r) : Node d r × Node d r :=
  (base (rank z),base (rank z+1))
def key (z : Job d r) (i : ℕ) : Node d r × Node d r :=
  (grid (loc z i),grid (loc z (i+1)))

def toll (d r : ℕ) := 4*M d r + 2*K r + 3
noncomputable def need (z : Job d r) (i : ℕ) :=
  i + if rank z < i then toll d r + 1 else 0

/-- A forward excursion must pay the toll. If it crosses the failed edge
while avoiding the specified grid step, one extra unit is compulsory. -/
theorem pay (z : Job d r) (i : Fin (K r)) (u a b v : Job d r)
    (hr : row u = row a) (hc : col b = col v) (m l : ℕ)
    (t : Trace (step z i.val) (start a) (loc b (K r)) m)
    (h : need z (rank u) + 3 + entry a + m + (K r+slot v) ≤
       l+slot u+exitTime b) : need z (rank v+1) ≤ l+1 := by
  have sa := small a
  have sb := small b
  have slow : slot u ≤ entry a := by
    have := inside u
    unfold entry; omega
  have early : exitTime b ≤ K r+slot v := by unfold exitTime; omega
  have easy : need z (rank u) ≤ l := by omega
  by_cases back : rank v < rank u
  · unfold need at easy ⊢
    split_ifs at easy ⊢ <;> omega
  have forward := Nat.le_of_not_gt back
  suffices force : K r + w a + (if rank u ≤ rank z ∧ rank z ≤ rank v then 1 else 0) +
      2*off u + rank u ≤ m + w b + 2*off v + rank v by
    unfold need entry slot exitTime toll at h
    unfold need toll
    split_ifs at h force ⊢ <;> omega
  rcases same_or_gap forward with same | apart
  · have e : a.1 = b.1 := (Prod.mk.inj hr).1.symm.trans
      (same.trans (Prod.mk.inj hc).1.symm)
    have so : off u = off v := by unfold off; rw [same]
    obtain ⟨lb,eq⟩ := price e t
    split
    next crossed =>
      by_cases tight : K r+w a=m+w b ∧ rank u=rank v
      · obtain ⟨hw,avoid⟩ := eq tight.1
        have uz : u = z := rank_inj (by omega)
        have vz : v = z := rank_inj (by omega)
        have az : a = z := by
          subst u v
          have hw' := split_w hw
          exact Prod.ext (Prod.mk.inj hr).1.symm (Prod.ext (Prod.mk.inj hr).2.symm
            ((Prod.mk.inj hw').2.trans (Prod.mk.inj hc).2))
        subst a
        exact (avoid _ i.isLt rfl).elim
      omega
    next => omega
  · split <;> omega

inductive Safe (z : Job d r) (i : Fin (K r)) : Node d r → ℕ → Prop
  | main (j l : ℕ) : need z j ≤ l → Safe z i (base j) l
  | left (u : Job d r) (j l : ℕ) : need z (rank u)+1+j ≤ l+slot u →
      Safe z i (enter (row u) j) l
  | mid (u a : Job d r) (p : Point) (m l : ℕ) : row u = row a →
      Trace (step z i.val) (start a) p m →
      need z (rank u)+2+entry a+m ≤ l+slot u → Safe z i (grid p) l
  | right (u a b : Job d r) (m j l : ℕ) : row u = row a →
      Trace (step z i.val) (start a) (loc b (K r)) m →
      need z (rank u)+3+entry a+m+j ≤ l+slot u+exitTime b →
      Safe z i (leave (col b) j) l

def Survive (z : Job d r) (i : Fin (K r)) (x y : Node d r) :=
  Arc x y ∧ (x,y) ≠ gate z ∧ (x,y) ≠ key z i.val

theorem advance {z : Job d r} {i : Fin (K r)} {x y : Node d r} {l : ℕ}
    (s : Safe z i x l) (h : Survive z i x y) : Safe z i y (l+1) := by
  obtain ⟨e,f,g⟩ := h
  cases e with
  | main j =>
    cases s with
    | main _ _ h =>
      have ne : j ≠ rank z := by rintro rfl; exact f rfl
      apply Safe.main
      unfold need at *
      split_ifs at * <;> omega
  | take u =>
    cases s with
    | main _ _ h => exact .left u _ _ (by omega)
  | grow x t =>
    cases s with
    | left u _ _ h => exact .left u _ _ (by omega)
  | into a =>
    generalize eq : row a = x at s
    cases s with
    | left u _ _ h => exact .mid u a _ 0 _ eq.symm .nil (by omega)
  | hop p b _ =>
    cases s with
    | mid u a _ m _ hr t h =>
      refine .mid u a _ (m+1) _ hr (.snoc b t ?_) (by omega)
      intro bad
      apply g
      exact Prod.ext (congrArg grid (Prod.mk.inj bad).1) (congrArg grid (Prod.mk.inj bad).2)
  | out b =>
    cases s with
    | mid u a _ m _ hr t h => exact .right u a b m _ _ hr t (by omega)
  | rise x t =>
    cases s with
    | right u a b m _ _ hr t h => exact .right u a b m _ _ hr t (by omega)
  | back v =>
    generalize eq : col v = x at s
    cases s with
    | right u a b m _ _ hr t h =>
      exact .main _ _ (pay z i u a b v hr eq.symm m l t h)

theorem barrier (z : Job d r) (i : Fin (K r)) {l : ℕ}
    (p : Path (Survive z i) (base 0) (base (M d r)) l) :
    M d r + toll d r < l := by
  have walk {x y : Node d r} {m : ℕ} (q : Path (Survive z i) x y m) :
      ∀ j, Safe z i x j → Safe z i y (j+m) := by
    induction q with
    | nil => exact fun _ h => h
    | step e _ ih =>
      intro j h
      rw [show ∀ a b : ℕ, a+(b+1) = a+1+b from by intros; omega]
      exact ih _ (advance h e)
  have h := walk p 0 (.main _ _ (by simp [need]))
  cases h with
  | main _ _ b =>
    simp only [need,ite_eq_left (inside z).1] at b
    omega

end VeryFaulty.Detour
