import Approved
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Algorithmic.Arithmetic
open Learn Quad
variable {V I : Type} [Fintype V]
def R := (Rat.castHom ℝ).fieldRange
def RatVec (x : I → ℝ) := ∀ i, x i ∈ R

theorem rc (i : ℕ) : (i:ℝ) ∈ R := RingHom.mem_fieldRange.mpr ⟨i,by simp⟩
theorem ra {u : ℝ} (hu : u ∈ R) : |u| ∈ R := by
  rcases le_total 0 u with h|h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; exact R.neg_mem hu

theorem rrect {A : Mat V} (h : RatVec A) (C : Cut V) : rect A C ∈ R := by
  apply R.sum_mem
  intro p _
  split
  · exact h p
  · exact R.zero_mem

theorem uniform : RatVec (unif V) := fun _ => R.div_mem R.one_mem (rc _)

theorem scores (a : (V → ℝ) → V → ℝ) (ha : ∀ z, RatVec (a z)) (t : ℕ) :
    RatVec (run a t) := by
  induction t with
  | zero => exact fun _ => R.zero_mem
  | succ t ih =>
    intro i
    rw [run_step,update,max_def]
    split
    · exact R.add_mem (ih i) (R.sub_mem (ha _ i) (rc _))
    · exact R.zero_mem

theorem plays {x : V → ℝ} (hx : RatVec x) : RatVec (play x) := by
  unfold play
  split
  · exact fun i => R.div_mem (hx i) (R.sum_mem (fun k _ => hx k))
  · exact uniform

theorem outer (A : Mat V) (τ : ℝ) (Q : Mat V → Cut V) (c : Mat V → V → ℝ) (r t : ℕ) :
    RatVec (state A τ Q c r t) := plays (scores _ (fun _ _ => rc _) t)

theorem inner (A : Mat V) (P : ℝ) (j t : ℕ) : RatVec (history A P j t) := by
  apply plays
  apply scores
  intro z i
  unfold pay
  split
  · exact R.zero_mem
  · exact rc _

theorem cert (A : Mat V) (Q : Mat V → Cut V) (κ : ℕ) : RatVec (certificate Q κ A) := by
  unfold certificate Quad.choose
  split
  · exact uniform
  split
  · intro i
    exact R.div_mem (R.add_mem (R.mul_mem (rc _) (inner _ _ _ _ i)) (uniform i))
      (R.add_mem (rc _) R.one_mem)
  · exact uniform

theorem rweights {z : V → ℝ} (hz : RatVec z) : RatVec (weights z) :=
  fun i => R.add_mem (hz i) (uniform i)

theorem add_scale {x y : I → ℝ} (hx : RatVec x) (hy : RatVec y) {a : ℝ} (ha : a ∈ R) :
    RatVec (y + a • x) := fun i => R.add_mem (hy i) (R.mul_mem ha (hx i))

theorem rpair {M : Mat V} {u : V → ℝ} (hm : RatVec M) (hu : RatVec u)
    {x y : X V} (hx : RatVec x) (hy : RatVec y) : pair M u x y ∈ R :=
  R.sub_mem (R.sum_mem (fun i _ => R.mul_mem (hu i)
    (R.add_mem (R.mul_mem (hx _) (hy _)) (R.mul_mem (hx _) (hy _)))))
    (R.sum_mem (fun p _ => R.mul_mem (R.mul_mem (hm p) (hx _)) (hy _)))

theorem elimination {M : Mat V} {u : V → ℝ} (hm : RatVec M) (hu : RatVec u)
    (t : ℕ) (l : List (X V)) (hl : ∀ x ∈ l, RatVec x) (v : X V)
    (hv : (form M u).test t l = some v) : RatVec v := by
  let b := form M u
  have q {x} (hx : RatVec x) : b.q x ∈ R := rpair hm hu hx hx
  have B {x y} (hx : RatVec x) (hy : RatVec y) : b.B x y ∈ R :=
    R.add_mem (rpair hm hu hx hy) (rpair hm hu hy hx)
  induction t generalizing l with
  | zero => simp [Pivot.Form.test] at hv
  | succ t ih =>
    cases l with
    | nil => simp [Pivot.Form.test] at hv
    | cons x l =>
      have hx := hl x (by simp)
      have hy : ∀ y ∈ l, RatVec y := fun y h => hl y (List.mem_cons_of_mem _ h)
      rw [Pivot.Form.test] at hv
      split at hv
      · exact Option.some.inj hv ▸ hx
      split at hv
      · split at hv
        · rename_i y he
          have h := hy y (List.mem_of_find?_eq_some he)
          exact Option.some.inj hv ▸ add_scale hx h
            (R.div_mem (R.neg_mem (R.add_mem (q h) R.one_mem)) (B hx h))
        · exact ih l hy hv
      · refine ih _ ?_ hv
        intro z hz
        obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hz
        have h := hy y mem
        have two : (2:ℝ) ∈ R := by simp
        exact add_scale hx h (R.div_mem (R.neg_mem (B hx h)) (R.mul_mem two (q hx)))

theorem pivot {M : Mat V} {P : ℝ} {p : V → ℝ} {j : ℕ} (hm : RatVec M) (hp : P ∈ R)
    (hz : RatVec p) {v : X V} (hv : check M P j p = some v) : RatVec v := by
  refine elimination hm (u := scaled P j p) (fun i => R.mul_mem hp
    (R.add_mem (R.mul_mem (rc _) (hz _)) (uniform i))) _ _ ?_ v hv
  intro x h i
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
  rw [Pi.basisFun_apply,Pi.single_apply]
  split
  · exact R.one_mem
  · exact R.zero_mem

end GraphRegularity.Algorithmic.Arithmetic
