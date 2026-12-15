import OnlineReachabilityPreservers.PineNormalize

/-! Failure forces one probability law controlling all the nominated subsets at once. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Pine
open Finset
noncomputable section
variable {V J : Type} [DecidableEq V] [Fintype J]
variable {U S : Finset V} {F : Finset (Finset V)} {t : J → Finset V}
variable {w : J → ℝ} {x : V → ℝ}


def Wide (U : Finset V) (F : Finset (Finset V)) (L : ℝ) :=
  ∃ S ⊆ U, L ≤ (S.card:ℝ) ∧ ∀ e ∈ F, ¬ e ⊆ S

def Aim (F : Finset (Finset V)) (D : Finset V → Finset V) :=
  ∀ e ∈ F, (D e).Nonempty ∧ D e ⊆ e

theorem law {L : ℝ} {D : Finset V → Finset V}
    (bad : ¬ Wide U F L) (aim : Aim F D) (inside : ∀ j, t j ⊆ U)
    (box : ∀ v ∈ U, 0 ≤ x v ∧ x v ≤ 1) (large : L < ∑ v ∈ U, x v) :
    ∃ μ : ↥F → ℝ, (∀ e, 0 ≤ μ e) ∧ ∑ e, μ e = 1 ∧ ∀ j,
      ((∑ v ∈ U, x v)-L)*(∑ e, μ e * part e.val (D e.val) (t j)) ≤ ∏ v ∈ t j, x v := by
  have pop : Nonempty ↥F := by
    by_contra none
    have le : ∑ v ∈ U, x v ≤ (U.card:ℝ) := by
      simpa using sum_le_sum (s := U) (fun v m => (box v m).2)
    exact bad ⟨U,Subset.rfl,large.le.trans le,fun e m => (none ⟨⟨e,m⟩⟩).elim⟩
  let B := (∑ v ∈ U, x v)-L
  let a (e : ↥F) (j : J) := part e.val (D e.val) (t j)
  let b (j : J) := ∏ v ∈ t j, x v
  have pos : 0 < B := sub_pos.mpr large
  have cost (j) : 0 ≤ b j := prod_nonneg fun v m => (box v (inside j m)).1
  suffices h : ¬ ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧
      ∀ e, ∑ j, w j*b j < ∑ j, w j*(B*a e j) by
    obtain ⟨μ,p,one,le⟩ := mixture (fun e j => B*a e j) b h
    refine ⟨μ,p,one,fun j => ?_⟩
    rw [mul_sum]
    exact (sum_congr rfl (fun e _ => mul_left_comm B (μ e) (a e j))).trans_le (le j)
  rintro ⟨w,pw,beats⟩
  obtain ⟨u,pu,low,high⟩ := normalize (a := a) pos cost pw beats
  have cover : Covers F t u := by
    intro e m
    obtain ⟨v,hv,ok⟩ := pivot (w := u) (t := t) (e := e) (aim e m).1 (high ⟨e,m⟩)
    exact ⟨v,(aim e m).2 hv,ok⟩
  obtain ⟨S,sub,amt,free⟩ := extract inside box pu cover
  apply bad
  refine ⟨S,sub,le_trans ?_ amt,free⟩
  change L ≤ (∑ v ∈ U, x v) - ∑ j, u j*b j
  unfold B at low
  linarith

end
end OnlineReachabilityPreservers.Pine
