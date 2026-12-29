import Directed.Midpoints
namespace Directed.Witness
open Finset
variable {V I K : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {h : ℕ}

def Tile.heads (t : Tile V h) := univ.image t.front
def Tile.tails (t : Tile V h) := univ.image t.back

variable {R : V → V → Prop} {d : V → K} {ε : K} {t : Tile V h}

omit [Fintype V] [IsStrictOrderedRing K] in
theorem Good.heads (h1 : Good R d ε t) : t.heads.card = h := by
  simp [Tile.heads,card_image_of_injective _ h1.front]
omit [Fintype V] [IsStrictOrderedRing K] in
theorem Good.tails (h1 : Good R d ε t) : t.tails.card = h := by
  simp [Tile.tails,card_image_of_injective _ h1.back]
omit [Fintype V] [IsStrictOrderedRing K] in
theorem Good.head_mem (h1 : Good R d ε t) : t.heads ⊆ t.used := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact h1.first i
omit [Fintype V] [IsStrictOrderedRing K] in
theorem Good.tail_mem (h1 : Good R d ε t) : t.tails ⊆ t.used := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact h1.last i

/-- Cauchy–Schwarz with a constant-length suffix as base. Multiple occurrences
of an identical path in distinct demands are counted separately. -/
theorem overlap (q : I → Tile V h) (d : I → V → K)
    (hg : ∀ i, Good R (d i) ε (q i)) (C : K) (hc : 0 ≤ C)
    (hb : ∀ j, ∑ i, ((univ.filter fun k => (q j).back k ∈ (q i).tails).card:K) ≤ C) :
    (Fintype.card I:K) * h^2 ≤ Fintype.card V * C := by
  classical
  let a (i : I) (x : V) : K := if x ∈ (q i).tails then 1 else 0
  let deg (x : V) := ∑ i, a i x
  have hmass : ∑ x, deg x = (Fintype.card I:K) * h := by
    unfold deg
    rw [sum_comm]
    have eq (i : I) : ∑ x, a i x = (h:K) := by
      unfold a
      rw [sum_boole]
      simp [(hg i).tails]
    simp [eq,nsmul_eq_mul]
  have hdot (i j : I) : ∑ x, a j x * a i x =
      ((univ.filter fun k => (q j).back k ∈ (q i).tails).card:K) := by
    change ∑ x, (if x ∈ (q j).tails then (1:K) else 0) * a i x = _
    simp only [ite_mul,one_mul,zero_mul]
    rw [sum_ite_mem,univ_inter]
    unfold Tile.tails
    rw [sum_image (hg j).back.injOn]
    exact sum_boole _ _
  have hsq : ∑ x, (deg x)^2 ≤ (Fintype.card I:K) * C := by
    calc
      _ = ∑ j, ∑ i, ∑ x, a j x * a i x := by
        simp only [deg,sq,sum_mul,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => mul_comm _ _
      _ ≤ ∑ _ : I, C := sum_le_sum fun j _ => by simp_rw [hdot]; exact hb j
      _ = _ := by simp [nsmul_eq_mul]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:K)) deg
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,hmass] at hcs
  by_cases hi : Fintype.card I = 0
  · rw [hi,Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (by assumption)
  have hi' : 0 < (Fintype.card I:K) := by exact_mod_cast Nat.pos_of_ne_zero hi
  apply le_of_mul_le_mul_left _ hi'
  linarith only [hcs.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))]
end Directed.Witness
