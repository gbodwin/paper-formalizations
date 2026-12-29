import Encoding
noncomputable section
open scoped Classical
open Matrix Finset
namespace GraphRegularity.Cost
variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}
def axis (i : I) : I → ℝ := Pi.basisFun ℝ I i
def width (n b : ℕ) := minorBits n b + minorBits n b

theorem delta (i k : I) : axis i k = if k = i then 1 else 0 := by
  simp [axis,Pi.basisFun_apply,Pi.single_apply]
theorem bitDelta (i k : I) : Bits b (axis i k) := by
  rw [delta]; split
  · exact Bits.one
  · exact Bits.zero

theorem cramerBits (A : Matrix I I ℝ) (ha : ∀ i j, Bits b (A i j))
    (hinj : Function.Injective A.mulVec) {z : I → ℝ} {i : I}
    (e : A *ᵥ z = axis i) (j : I) : Bits (width (Fintype.card I) b) (z j) := by
  have hn := ((A.isUnit_iff_isUnit_det).mp (mulVec_injective_iff_isUnit.mp hinj)).ne_zero
  have d := Matrix.cramer_apply A (axis i) j
  rw [Matrix.cramer_eq_adjugate_mulVec,← e,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
    Matrix.smul_mulVec,Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul,e] at d
  rw [show z j = (A.updateCol j (axis i)).det / A.det by rw [← d,mul_div_cancel_left₀ _ hn]]
  apply (detBound (A.updateCol j (axis i)) (b := b) ?_).div (detBound A ha)
  intro u v
  rw [Matrix.updateCol_apply]; split
  · exact bitDelta _ _
  · exact ha _ _

variable (a : Pivot.Form (I → ℝ))

def grid (i j : I) := a.B (axis i) (axis j)
theorem evalGrid (i : I) (v : I → ℝ) : grid a i ⬝ᵥ v = a.B (axis i) v := by
  have h (s : Finset I) : ∑ k ∈ s, grid a i k * v k = a.B (axis i) (∑ k ∈ s, v k • axis k) := by
    induction s using Finset.induction_on with
    | empty => simpa using (a.scale (axis i) v 0).symm
    | @insert k s hk ih =>
      rw [sum_insert hk,sum_insert hk,ih,a.add,a.scale,mul_comm]
      rfl
  have e : (∑ k, v k • axis k) = v := by
    simpa only [axis,Pi.basisFun_repr] using (Pi.basisFun ℝ I).sum_repr v
  exact (h univ).trans (by rw [e])

/-- A linear system tracks the original row constraints of the active axes.
Only a positive pivot replaces its coordinate equation by a form equation. -/
structure Frame (b : ℕ) (l : List I) (w : I → I → ℝ) (A : Matrix I I ℝ) : Prop where
  inject : Function.Injective A.mulVec
  bits : ∀ i j, Bits b (A i j)
  solve : ∀ i ∈ l, A *ᵥ w i = axis i
  row : ∀ i ∈ l, ∀ j ∈ l, a.B (w i) (w j) = a.B (axis i) (w j)

variable {a} {l : List I} {i : I} {A : Matrix I I ℝ} {w : I → I → ℝ}
theorem pivotStep (symm : ∀ x y, a.B x y = a.B y x) (small : ∀ k j, Bits b (grid a k j))
    (h : Frame a b (i::l) w A) (out : i ∉ l) (pos : a.q (w i) ≠ 0) :
    Frame a b l (a.project (w i) ∘ w) (A.updateRow i (grid a i)) := by
  let T := A.updateRow i (grid a i)
  have ev (x : I → ℝ) (k) :
      (T *ᵥ x) k = if k = i then a.B (axis i) x else (A *ᵥ x) k := by
    change T k ⬝ᵥ x = _
    have eq : T k = if k = i then grid a i else A k := by
      ext; simp [T,Matrix.updateRow_apply,ite_apply]
    rw [eq]; split
    · exact evalGrid a i x
    · rfl
  have hi : i ∈ i::l := by simp
  have tail (j) (hj : j ∈ l) : j ∈ i::l := List.mem_cons_of_mem i hj
  have hz (j) : a.B (w i) (a.project (w i) (w j)) = 0 := by
    rw [Pivot.Form.project,a.add,a.scale,a.diag,div_mul_cancel₀ _ (mul_ne_zero (by norm_num) pos),
      add_neg_cancel]
  have red (k j) (hk : k ∈ i::l) (hj : j ∈ l) :
      a.B (w k) (a.project (w i) (w j)) = a.B (axis k) (a.project (w i) (w j)) := by
    rw [Pivot.Form.project,a.add,a.scale,h.row k hk j (tail j hj),h.row k hk i hi,a.add,a.scale]
  constructor
  · suffices ∀ v, T *ᵥ v = 0 → v = 0 by
      intro x y eq
      exact sub_eq_zero.mp (this _ (by rw [Matrix.mulVec_sub,eq,sub_self]))
    intro v hv
    let t := (A *ᵥ v) i
    have g : v = t • w i := by
      apply h.inject
      rw [Matrix.mulVec_smul,h.solve i hi]
      ext k
      rw [Pi.smul_apply,smul_eq_mul,delta]
      split
      · subst k; simp [t]
      · have u := congrFun hv k
        rw [ev,ite_eq_right ‹_›,Pi.zero_apply] at u
        rw [u,mul_zero]
    have u := congrFun hv i
    rw [ev,ite_eq_left rfl,Pi.zero_apply,g,a.scale,← h.row i hi i hi,a.diag] at u
    have ht := (mul_eq_zero.mp u).resolve_right (mul_ne_zero (by norm_num) pos)
    rw [g,ht,zero_smul]
  · intro k j
    rw [Matrix.updateRow_apply]
    split
    · exact small _ _
    · exact h.bits _ _
  · intro j hj
    ext k
    have ne : i ≠ j := by rintro rfl; contradiction
    change (T *ᵥ a.project (w i) (w j)) k = _
    rw [ev]
    split
    · subst k; rw [← red i j hi hj,hz,delta,ite_eq_right ne]
    · rw [Pivot.Form.project,Matrix.mulVec_add,Matrix.mulVec_smul,h.solve j (tail j hj),
        h.solve i hi,Pi.add_apply,Pi.smul_apply,smul_eq_mul,delta i,ite_eq_right ‹_›,mul_zero,add_zero]
  · intro k hk j hj
    simp only [Function.comp_apply]
    rw [← red k j (tail k hk) hj,symm (a.project _ (w k)),show a.project (w i) (w k) = w k + (-a.B (w i) (w k) / (2*a.q (w i))) • w i from rfl,
      a.add,a.scale,symm _ (w i),hz,mul_zero,add_zero,symm]

/-- Every active coordinate, including those just before termination.
We follow both possible tails of the test, allowing early exits. -/
def Safe (a : Pivot.Form (I → ℝ)) (d : ℕ) : ℕ → List (I → ℝ) → Prop
  | 0,_ => True
  | _+1,[] => True
  | t+1,x::l => (∀ y ∈ x::l, ∀ k, Bits d (y k)) ∧
    (a.q x = 0 → Safe a d t l) ∧
    (a.q x ≠ 0 → Safe a d t (l.map (a.project x)))

theorem pivots (symm : ∀ x y, a.B x y = a.B y x) (small : ∀ k j, Bits b (grid a k j))
    (t : ℕ) (h : Frame a b l w A) (nd : l.Nodup) :
    Safe a (width (Fintype.card I) b) t (l.map w) := by
  induction t generalizing l w A with
  | zero => trivial
  | succ t ih =>
    cases l with
    | nil => trivial
    | cons i l =>
      rw [List.map_cons,Safe]
      obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
      refine ⟨?_,fun _ => ih (A := A) ?_ tail,fun hp => ?_⟩
      · rw [← List.map_cons]
        intro y hy k
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
        exact cramerBits _ h.bits h.inject (h.solve j hj) k
      · exact ⟨h.inject,h.bits,fun j hj => h.solve j (List.mem_cons_of_mem _ hj),
          fun k hk j hj => h.row k (List.mem_cons_of_mem _ hk) j (List.mem_cons_of_mem _ hj)⟩
      · rw [List.map_map]
        exact ih (pivotStep symm small h out hp) tail

theorem axesSafe (symm : ∀ x y, a.B x y = a.B y x) (small : ∀ k j, Bits b (grid a k j)) :
    Safe a (width (Fintype.card I) b) (Fintype.card I) (Pivot.Form.axes I) := by
  apply pivots symm small (A := 1) (w := axis) (l := univ.toList) _ _ (nodup_toList _)
  constructor
  · intro x y he
    simpa using he
  · intro k j
    rw [Matrix.one_apply]; split
    · exact Bits.one
    · exact Bits.zero
  · intro j _; simp
  · intros; rfl

end GraphRegularity.Cost
