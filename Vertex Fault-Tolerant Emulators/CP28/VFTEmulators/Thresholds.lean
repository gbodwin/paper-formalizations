import VFTEmulators.Counting

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section

/-- The two subpath capacities at an even maximum edge multiply to one power
of τ below the capacity for the whole path. -/
theorem split_slots {h j : ℕ} (τ : ℕ) (even : h % 2 = 0) (pos : 1 ≤ h) (le : h ≤ j) :
    τ^((h-1)/2) * τ^((j-h)/2) * τ = τ^(j/2) := by
  rw [← pow_add,← pow_succ,show (h-1)/2 + (j-h)/2 + 1 = j/2 by omega]

theorem rejection_charge {prev new rej A τ M : ℕ} (size : new ≤ M*A)
    (limit : 2*M ≤ τ) (sub : rej ≤ new) (filled : 0 < rej → τ*A ≤ prev+new) :
    τ*rej ≤ 2*M*prev := by
  by_cases h : 0 < rej
  · have twice : τ*A ≤ 2*prev := by
      have le := Nat.mul_le_mul_right A limit
      nlinarith only [size,le,filled h]
    calc
      _ ≤ τ*(M*A) := Nat.mul_le_mul_left _ (sub.trans size)
      _ = M*(τ*A) := by ring
      _ ≤ M*(2*prev) := Nat.mul_le_mul_left _ twice
      _ = _ := by ring
  simp [show rej = 0 by omega]

/-- Deterministic core of Lemma 3.6. I indexes endpoint pairs. M bounds the
number of choices of position and direction for the completing edge. -/
theorem lemma_3_6 {I : Type*} (S : Finset I) (prev new rej : I → ℕ)
    {j k d A τ M : ℕ} (hj : 2 ≤ j) (pos : 0 < τ)
    (mass : ∑ i ∈ S, prev i ≤ A*d^(j-1))
    (size : ∀ i ∈ S, new i ≤ M*τ^(j/2-1))
    (sub : ∀ i ∈ S, rej i ≤ new i)
    (filled : ∀ i ∈ S, 0 < rej i → τ^(j/2) ≤ prev i + new i)
    (limit : 2*M ≤ τ) (large : 8*k*M*A ≤ τ) :
    4*k*(∑ i ∈ S, rej i) ≤ d^(j-1) := by
  have charge : ∀ i ∈ S, τ*rej i ≤ 2*M*prev i := by
    intro i hi
    apply rejection_charge (size i hi) limit (sub i hi)
    intro h
    rw [← pow_succ',show j/2-1+1 = j/2 by omega]
    exact filled i hi h
  have sum := sum_le_sum charge
  rw [← mul_sum,← mul_sum] at sum
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = 4*k*(τ*∑ i ∈ S, rej i) := by ring
    _ ≤ 4*k*(2*M*(A*d^(j-1))) := Nat.mul_le_mul_left _ (sum.trans (Nat.mul_le_mul_left _ mass))
    _ = 8*k*M*A*d^(j-1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ large

variable {B V : Type*} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {k d f τ : ℕ} {G : Graph B} {π : B → V} {F : Sym2 B → Finset V}
  {P : Sym2 B → Fin k → Finset (Finset V)} {ρ : Sym2 B → ℕ}
  {takePath : List (Sym2 B) → Prop} {input : Graph V} {W : Sym2 V → ℝ≥0∞}
  {prefixH : Sym2 B → Graph V}

local notation "N" => Fintype.card V

/-- Each dispersed path receives its endpoint pair and its place within
that pair's quota. The counting argument needs just an injective labeling. -/
def WithinQuota (G : Graph B) (π : B → V) (ρ : Sym2 B → ℕ) (F : Sym2 B → Finset V)
    (k τ : ℕ) (takePath : List (Sym2 B) → Prop) :=
  ∃ label : List (Sym2 B) → V × V × Fin (τ^(k/2)),
    Set.InjOn label {p | SALAD G π ρ F k takePath p}

theorem lemma_3_4 (c : Fin d) (hk : 0 < k) (hd : 4*f ≤ d)
    (h : CleanBounds G π F P f d) (hg : LoopFree G) (hw : Set.InjOn ρ ↑G)
    (bucketSize : 16*k*d*Fintype.card B ≤ 2*G.card + 16*k*d*N)
    (record : GreedyRecord G π ρ F f k input W prefixH)
    (cv : Covers G π ρ F P takePath) (unique : Set.InjOn (projectEdge π) ↑G)
    (quota : WithinQuota G π ρ F k τ takePath)
    (scale : N*τ^(k/2) < d^k) :
    G.card ≤ 8*k*d*N := by
  by_contra! high
  have buckets : 4*k*d*Fintype.card B ≤ G.card := by
    nlinarith only [bucketSize,high]
  have many : 4*N*d ≤ G.card := by
    calc
      _ = 4*1*d*N := by ring
      _ ≤ 8*k*d*N := by gcongr <;> omega
      _ ≤ _ := high.le
  obtain ⟨T,lower,lift⟩ := lemma_3_3 c hk hd h hg hw buckets many record cv unique
  obtain ⟨label,inj⟩ := quota
  choose path ok eq using lift
  let code := fun t : ↥T => label (path t t.property)
  have hi : Function.Injective code := by
    intro x y he
    have same := inj (ok x x.property) (ok y y.property) he
    apply Subtype.ext
    exact (eq x x.property).symm.trans ((congrArg (List.map (projectEdge π)) same).trans
      (eq y y.property))
  have upper := Fintype.card_le_of_injective code hi
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at upper
  have pos : 0 < N := by
    obtain ⟨e,he⟩ := card_pos.mp ((Nat.zero_le _).trans_lt high)
    exact Fintype.card_pos_iff.mpr ⟨leftEnd π e⟩
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left scale pos)) (lower.trans upper)

end
end VFTEmulators
