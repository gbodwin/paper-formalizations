import LightEFTSpanners.CorrectedPackingPolynomial

/-! Close the forest component of the binary job. Both algorithms
now use the same executable packing without a forest oracle. The
only remaining producer premise is the paid seed computation. -/
namespace LightEFTSpanners.Raw.Binary
open LightSpanners Pack.Meter StoredForestHosts Polynomial
variable {n : ℕ}

abbrev SeedMachine (n : ℕ) := List (Row n) → ℕ → SeedData n × ℕ

def GivenSeed (seed : SeedMachine n) (cost : List (Row n) → ℕ → ℕ) :=
  ∀ xs, Valid xs → ∀ q, q+2 < n → seedOK xs q (seed xs q).1 ∧ (seed xs q).2 ≤ cost xs q

def PolynomialSeed (seed : ∀ n, SeedMachine n) :=
  ∃ (cost : ∀ n, List (Row n) → ℕ → ℕ) (p : Polynomial ℕ),
    (∀ n, GivenSeed (seed n) (cost n)) ∧
    ∀ n (xs : List (Row n)) (q f k s : ℕ) (eps eta : ℚ), Valid xs →
      cost n xs q ≤ p.eval (size xs f k s eps eta)

def assemble (seed : SeedMachine n) : Front n where
  seed := seed
  pack xs Z q :=
    let out := packed xs Z q
    (Pack.read out.1,out.2)

def alongside (cost : List (Row n) → ℕ → ℕ) (xs : List (Row n)) (q : ℕ) :=
  cost xs q + Pack.Meter.budget n xs.length

theorem assembled_contract {seed : SeedMachine n} {cost : List (Row n) → ℕ → ℕ}
    (hs : GivenSeed seed cost) : (assemble seed).Contract (alongside cost) := by
  intro xs hv q hq
  obtain ⟨hz,hcost⟩ := hs xs hv q hq
  obtain ⟨he,hb⟩ := packed_spec xs (seed xs q).1.1 (show q+1 ≤ n by omega)
  dsimp only [assemble]
  rw [he]
  exact ⟨hz,Pack.produce_spec hv hz.2.1,Pack.produce_length _ _ _,Nat.add_le_add hcost hb⟩

theorem assembled_polynomial {seed : ∀ n, SeedMachine n} (hs : PolynomialSeed seed) :
    PolynomialFront (fun n => assemble (seed n)) := by
  obtain ⟨cost,p,hcorrect,hcost⟩ := hs
  obtain ⟨r,hr⟩ := uniform_packing
  refine ⟨fun n => alongside (cost n),p+r,fun n => assembled_contract (hcorrect n),?_⟩
  intro n xs q f k s eps eta hv
  rw [eval_add]
  exact Nat.add_le_add (hcost n xs q f k s eps eta hv) (hr n xs f k s eps eta)

theorem polynomial_of_seed (seed : ∀ n, SeedMachine n) (hs : PolynomialSeed seed) :
    ∃ p : Polynomial ℕ, ∀ n (xs : List (Row n)), Valid xs →
      ∀ (f k s : ℕ) (eps : ℚ), 2 ≤ f → 0 < k → 0 < eps →
        Verified xs (2*f) f k s eps
          (2+256*(f:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k)))
          (p.eval (size xs f k s eps 0)) (two (assemble (seed n)) xs f k s eps) ∧
        ∀ eta : ℚ, 0 < eta →
          Verified xs ⌊(2+(eta:ℝ))*(f:ℝ)⌋₊ f k s eps
            (2+256*extremalLightness n ((1+(eps:ℝ))*(2*k))/(eta:ℝ))
            (p.eval (size xs f k s eps eta)) (three (assemble (seed n)) xs f k s eps eta) :=
  conditional_polynomial _ (assembled_polynomial hs)

end LightEFTSpanners.Raw.Binary
