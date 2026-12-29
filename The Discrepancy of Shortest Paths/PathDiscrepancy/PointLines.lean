import PathDiscrepancy.Progression

/-! Diagnostic for page 32, lines 17–18. The point columns are all kept.
Each row projects to a finite consecutive arithmetic progression. -/
namespace PathDiscrepancy.Residue
open Finset
variable {V I : Type*} [DecidableEq V]

theorem point_lines (P : Finset I) (U : Finset V) (row : I → Finset V)
    (proj : V → ℕ) (pt : I → ℕ → V) (a d L : I → ℕ) (h B : ℕ)
    (prime : Nat.Prime (2*h+1)) (sub : ∀ i ∈ P, row i ⊆ U)
    (span : ∀ i ∈ P, row i = (range (L i)).image (pt i))
    (ap : ∀ i ∈ P, ∀ j < L i, proj (pt i j) = a i + d i * j)
    (step : ∀ i ∈ P, 0 < d i ∧ d i < 2*h+1)
    (bound : ∀ i ∈ P, L i / (2*h+1) ≤ B) :
    ∃ color : V → Bool, RMS.squares P row U color ≤ P.card * ((B+1)^2 + h) := by
  let p := 2*h+1
  let S := fun i => tailSet (progression p (a i) (d i)) p (L i/p) (L i%p)
  let u := fun i => ((L i/p:ℕ):ℤ) + incidence (S i) (2*h)
  let A := fun i => imbalance h (S i)
  obtain ⟨c,hc⟩ := greedy P u A (range h)
  let color := fun x => shade h c (proj x % p)
  have val : ∀ i ∈ P, linearAnswer U (row i) color =
      u i + ∑ j ∈ range h, A i j * sign (c j) := by
    intro i hi
    obtain ⟨pos,lt⟩ := step i hi
    have inj : Set.InjOn (pt i) (range (L i)) := by
      intro j hj k hk e
      have z := congrArg proj e
      rw [ap i hi j (mem_range.mp hj),ap i hi k (mem_range.mp hk)] at z
      exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel z)
    rw [linearAnswer_eq,inter_eq_right.mpr (sub i hi),span i hi,sum_image inj]
    refine Eq.trans ?_ (line (a i) (d i) h (L i) prime pos lt c)
    apply sum_congr rfl
    intro j hj
    simp only [color,ap i hi j (mem_range.mp hj),progression,p]
  have first : (∑ i ∈ P, (u i)^2) ≤ (P.card:ℤ)*((B:ℤ)+1)^2 := by
    calc
      _ ≤ ∑ _ ∈ P, ((B:ℤ)+1)^2 := by
        apply sum_le_sum
        intro i hi
        have b : L i / p ≤ B := bound i hi
        have z : 0 ≤ u i ∧ u i ≤ (B:ℤ)+1 := by
          unfold u incidence
          generalize L i / p = q at b ⊢
          split <;> omega
        nlinarith
      _ = _ := by simp
  have second : (∑ j ∈ range h, ∑ i ∈ P, (A i j)^2) ≤ (h:ℤ) * P.card := by
    calc
      _ ≤ ∑ _ ∈ range h, ∑ _ ∈ P, (1:ℤ) := sum_le_sum fun j _ =>
        sum_le_sum fun i _ => small h (S i) j
      _ = _ := by simp
  refine ⟨color,?_⟩
  apply Int.ofNat_le.mp
  simp only [RMS.squares,Nat.cast_sum,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Int.natCast_natAbs,sq_abs]
  have eq : (∑ i ∈ P, linearAnswer U (row i) color ^ 2) =
      ∑ i ∈ P, (u i + ∑ j ∈ range h, A i j * sign (c j))^2 :=
    sum_congr rfl fun i hi => by rw [val i hi]
  rw [eq]
  exact hc.trans ((add_le_add first second).trans_eq (by ring))

end PathDiscrepancy.Residue
