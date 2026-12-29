import Directed.PolyVertex
namespace Directed.Poly
open Finset
open scoped Classical
variable {I J : Type} [Fintype J]

def On (S : Finset J) (x : J → ℚ) := ∀ j, j ∉ S → x j = 0

theorem dependence (T : Finset I) (S : Finset J) (A : I → J → ℚ) (e : T.card < S.card) :
    ∃ z, On S z ∧ (∀ i ∈ T, dot (A i) z = 0) ∧ ∃ j ∈ S, z j ≠ 0 := by
  classical
  induction T using Finset.induction_on generalizing S A with
  | empty =>
    obtain ⟨j,hj⟩ := card_pos.mp e
    exact ⟨fun k => if j=k then 1 else 0,fun k hk => ite_eq_right (by rintro rfl; contradiction),
      by simp, j,hj,by simp⟩
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi] at e
    by_cases p : ∃ j ∈ S, A i j ≠ 0
    · obtain ⟨j,hj,h⟩ := p
      let B (l : I) (k : J) := A l k - (A l j / A i j)*A i k
      obtain ⟨z,hz,v,k,hk,hne⟩ := ih (S.erase j) B (by rw [card_erase_of_mem hj]; omega)
      let t := -dot (A i) z / A i j
      let u (l : J) : ℚ := if j=l then 1 else 0
      have unit (a : J → ℚ) : dot a u = a j := by simp [dot,u,mul_ite]
      refine ⟨shift z u t,?_,?_,k,(mem_erase.mp hk).2,?_⟩
      · intro l hl
        have le : j ≠ l := by rintro rfl; contradiction
        simp [shift,hz l (by simp [hl]),u,le]
      · intro l hl
        rw [dot_shift,unit]
        rcases mem_insert.mp hl with rfl | hl
        · unfold t; rw [div_mul_cancel₀ _ h]; ring
        have eq : dot (A l) z - (A l j / A i j)*dot (A i) z = 0 := by
          simpa only [B,dot,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum] using v l hl
        rw [sub_eq_zero.mp eq]
        unfold t
        ring
      simp [shift,u,(mem_erase.mp hk).1.symm,hne]
    obtain ⟨z,hz,v,k,hk,hne⟩ := ih S A (by omega)
    refine ⟨z,hz,?_,k,hk,hne⟩
    intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · apply sum_eq_zero
      intro j _
      by_cases a : j ∈ S
      · exact mul_eq_zero_of_left (by_contra fun h => p ⟨j,a,h⟩) _
      rw [hz j a,mul_zero]
    exact v l hl

def supp (x : J → ℚ) := univ.filter fun j => x j ≠ 0

theorem sparse [Fintype I] {A : I → J → ℚ} {b : I → ℚ} {x : J → ℚ}
    (h : rigid A b x) : (supp x).card ≤ Fintype.card I := by
  by_contra! e
  obtain ⟨z,hz,v,k,_,ne⟩ := dependence univ (supp x) A (by rwa [card_univ])
  exact ne (h z (fun j hj => hz j (by simp [supp,hj])) (fun i _ => v i (mem_univ _)) k)
end Directed.Poly
