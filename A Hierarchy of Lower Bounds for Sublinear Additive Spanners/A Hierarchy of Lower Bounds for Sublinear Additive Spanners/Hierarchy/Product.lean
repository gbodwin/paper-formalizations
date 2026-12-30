import Hierarchy.Wiring

/-! Assemble the recursive obstacle product, including the canonical
walk with all other critical edges simultaneously removed. -/
set_option autoImplicit false
namespace Hierarchy.Product
noncomputable section
open Classical
variable {P Q V S X : Type} {d t r : ℕ}
variable (B : Block P Q V d t) (F : Track B.ask S X (r+1))

def stop (q : S × Q) (i : ℕ) (b : Bool) : Node P V X r t :=
  .inl (gate B r i (trace B F q i) b ((B.orient i).ask q.2 b))

abbrev usable (q : S × Q) := safe (edges B F) (critical B F) q

theorem cross (q : S × Q) {i : ℕ} (hi : live r i) :
    Walk (usable B F q) (stop B F q i false) (stop B F q i true) d := by
  have h' : i ≤ r+1 := by unfold live at hi; omega
  have m : ∀ a b, safe (B.orient i).edge (B.orient i).mark q.2 a b →
      usable B F q (insert P r t i (trace B F q i) a) (insert P r t i (trace B F q i) b) := by
    intro a b e
    refine ⟨.inner hi _ e.1, ?_⟩
    intro p g
    simp only [critical, insert, index_val h', true_and] at g
    have he := e.2 _ g.2
    apply Prod.ext _ he
    have h := g.1
    unfold trace at h
    rw [he] at h
    exact F.start _ _ h' h
  simpa only [insert, stop, gate, ↓reduceIte, hi] using
    ((B.orient i).route q.2).map (insert P r t i (trace B F q i)) m

theorem travel (hp : 0 < r*t) (q : S × Q) {i : ℕ} (hi : i < r+1) :
    Walk (usable B F q) (stop B F q i true) (stop B F q (i+1) false) (r*t) := by
  let w : Wire P X r := (⟨i,hi⟩, trace B F q i, B.ask q.2 (side i))
  have hw := F.follows q.1 q.2 i hi
  have h : Walk (usable B F q) (along B F w 0) (along B F w (r*t)) (r*t) :=
    walk_line _ fun j hj => ⟨.bridge _ hw.1 hj, fun p m => (clear B F p w hj m).elim⟩
  simpa [along, w, Nat.ne_of_gt hp, src, dst, stop, Block.enter, Block.exit, trace, hw.2] using h

def boundary (P V : Type) (r t : ℕ) (b : Bool) (x : X) : Node P V X r t :=
  .inl (index r (if b then r+1 else 0), x, none)

def query (q : S × Q) (b : Bool) := trace B F q (if b then r+1 else 0)

theorem route (hp : 0 < r*t) (q : S × Q) :
    Walk (usable B F q) (boundary P V r t false (query B F q false))
      (boundary P V r t true (query B F q true)) (dist d t r) := by
  have h : ∀ i, i ≤ r → Walk (usable B F q) (stop B F q 0 true) (stop B F q i true)
      (i*(r*t) + i*d) := by
    intro i hi
    induction i with
    | zero => simpa using Walk.nil (R := usable B F q) (stop B F q 0 true)
    | succ i ih =>
      have hw := ((ih (by omega)).join (travel B F hp q (i := i) (by omega))).join
        (cross B F q (i := i+1) ⟨by omega, hi⟩)
      rw [Nat.succ_mul, Nat.succ_mul, show i * (r*t) + r*t + (i*d + d) =
        i * (r*t) + i*d + r*t + d by omega]
      exact hw
  have hw := (h r le_rfl).join (travel B F hp q (i := r) (by omega))
  rw [dist, Nat.succ_mul, Nat.add_right_comm]
  simpa [stop, boundary, query, gate, live] using hw

/-- r = 2ℓ−1, so there are r inner copies and r+1 connecting paths
along each designated route. -/
def build (hp : 0 < r*t) :
    Block X (S × Q) (Node P V X r t) (dist d t r) (r*t) where
  port := boundary P V r t
  ask := query B F
  edge := edges B F
  mark := critical B F
  level := height B
  bonus := credit B F
  bounded := height_bound B F
  ends b x := by
    cases b <;> simp [height, level, boundary, localVal, start, dist, index, live]
  rises := rises B F
  exclusive := unique B F
  route := route B F hp
  cap := credit_bound B F
  atEnds q b := by
    cases b <;> simp [credit, bonus, boundary, query, localVal, index, live]
  drop := drops B F

end
end Hierarchy.Product
