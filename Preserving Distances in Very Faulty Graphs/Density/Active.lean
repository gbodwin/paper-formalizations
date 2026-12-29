import Density.Loss
import Obstacle.Premise
namespace VeryFaulty.Unit.Density
open Finset Matching AB
open scoped Classical
variable {I J C A : Type} {D M h : ℕ} [Fintype I]

/-- Only occupied first even junctions are counted. There is no charge
for unused vertices, port slots, clique edges or subdivision paths. -/
noncomputable def used (hh : 1 < h) (f : A ↪ Box D M)
    (s : I ↪ Box D M × Box D M) (t : J ↪ C × Grid D M h × Grid D M h)
    (R : I → J → Prop) (T : Finset J) (dir : I → J → A × A) :=
  (T.sigma (rows R)).image (fun p =>
    ((t p.1).1,move f (s p.2) (dir p.2 p.1) (⟨1,by omega⟩ : Fin (h+1))))

theorem active (hh : 1 < h) (f : A ↪ Box D M) (ρ : ℕ) (flat : ∀ a, norm (f a) = ρ)
    (s : I ↪ Box D M × Box D M) (t : J ↪ C × Grid D M h × Grid D M h)
    (R : I → J → Prop) (T : Finset J) (dir : I → J → A × A)
    (endpoints : ∀ i j, j ∈ T → R i j → (t j).2 = move f (s i) (dir i j) (Fin.last h))
    {n l B : ℕ} (dim : D ≤ B) (hl : 0 < l)
    (space : (used hh f s t R T dir).card ≤ n)
    (large : 8^(2*((2*B+4)*l)) < n) (many : n^(l+1) ≤ (Fintype.card I*T.card)^l) :
    n*(mass R T)^(2*((2*B+4)*l)) < (Fintype.card I*T.card)^(2*((2*B+4)*l)) := by
  let L := used hh f s t R T dir
  have mem (i j) (r : j ∈ T ∧ R i j) :
      ((t j).1,move f (s i) (dir i j) (⟨1,by omega⟩ : Fin (h+1))) ∈ L :=
    mem_image.mpr ⟨⟨j,i⟩,mem_sigma.mpr ⟨r.1,mem_filter.mpr ⟨mem_univ _,r.2⟩⟩,rfl⟩
  by_cases any : ∃ j ∈ T, ∃ i, R i j
  · obtain ⟨j,hj,i,r⟩ := any
    let lab : I → J → ↥L := fun u v => if e : v ∈ T ∧ R u v then ⟨_,mem u v e⟩
      else ⟨_,mem i j ⟨hj,r⟩⟩
    apply obstruction f hh ρ flat s t R T lab Subtype.val _ dim hl _ large many
    · intro u v hv e
      exact ⟨dir u v,endpoints u v hv e,by simp [lab,hv,e]⟩
    · simpa only [Fintype.card_coe] using space
  have z : mass R T = 0 := by
    apply sum_eq_zero
    intro j hj
    exact card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun i h => any ⟨j,hj,i,(mem_filter.mp h).2⟩))
  apply loss (by omega) hl large many
  intro q d
  rw [z,mul_zero] at d
  exact d.trans (Nat.zero_le _)

/-- In a full position grid, polynomially many steps automatically
bound the dimension even if the chosen dimension depends on n. -/
theorem gridDim (hh : 1 < h) (hm : 0 < M) {n B : ℕ}
    (fits : Fintype.card (Grid D M h) ≤ n) (scale : n ≤ h^B) : D ≤ B := by
  simp only [Grid,Box,Fintype.card_fun,Fintype.card_fin] at fits
  have l : h ≤ (h+1)*M := (Nat.le_succ h).trans (Nat.le_mul_of_pos_right _ hm)
  by_contra! gt
  exact (Nat.pow_lt_pow_right hh gt).not_ge ((Nat.pow_le_pow_left l _).trans (fits.trans scale))

set_option exponentiation.threshold 50000
/-- At the reviewed terminal scales, even a new choice of norms,
directions and active pairs in the 25-dimensional template has a
polynomial density loss. -/
theorem fixed (hh : 2^60 ≤ h) {m : ℕ} (f : A ↪ Box 25 m) (ρ : ℕ)
    (flat : ∀ a, norm (f a) = ρ)
    (s : I ↪ Box 25 m × Box 25 m) (t : J ↪ C × Grid 25 m h × Grid 25 m h)
    (R : I → J → Prop) (T : Finset J) (dir : I → J → A × A)
    (endpoints : ∀ i j, j ∈ T → R i j → (t j).2 = move f (s i) (dir i j) (Fin.last h))
    (space : (used (by omega : 1 < h) f s t R T dir).card ≤ h^1902)
    (many : h^2217 ≤ Fintype.card I*T.card) :
    h^1902*(mass R T)^756 < (Fintype.card I*T.card)^756 := by
  apply active (by omega) f ρ flat s t R T dir endpoints (B := 25) (l := 7) le_rfl
    (by decide) space
  · exact lt_of_lt_of_le (Nat.pow_lt_pow_left (by omega : 8 < h) (by decide : 756 ≠ 0))
      (Nat.pow_le_pow_right (by omega) (by decide))
  · apply le_trans _ (Nat.pow_le_pow_left many _)
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
end VeryFaulty.Unit.Density
