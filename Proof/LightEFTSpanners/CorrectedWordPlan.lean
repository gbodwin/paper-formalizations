import LightEFTSpanners.CorrectedExactPacking

/-! An executable request for a rectangular input of independent uniform
binary words. Only the probability semantics uses real numbers. A rejected
tape returns none. Both deterministic preparation stages can be replaced
without changing the statistical or controller argument. -/
namespace LightEFTSpanners.Raw
open SimpleGraph LightSpanners FiniteProbability Fair Hosts StoredForestHosts CorrectedRuntime
variable {n : ℕ}

structure Plan (n : ℕ) where
  J : Type
  fi : Fintype J
  de : DecidableEq J
  m : ℕ
  b : ℕ
  d : ℕ
  decoder : Decoder (TapeWords (Fin n) J m b d) (Result n)

abbrev Plan.Source (p : Plan n) := TapeWords (Fin n) p.J p.m p.b p.d

def Plan.bits (p : Plan n) :=
  let _ := p.fi
  cells (Fin n) p.J p.m p.d * p.b

def Plan.execute (p : Plan n) (x : p.Source) : Option (Result n) :=
  if p.decoder.ok x then some (p.decoder.value x) else none

noncomputable def Plan.failure (p : Plan n) (P : Result n → Prop) : ℝ :=
  let _ := p.fi
  let _ := p.de
  (tapeLaw (Fin n) p.J p.m p.b p.d).prob (fun x =>
    p.decoder.ok x ≠ true ∨ ¬ P (p.decoder.value x))

theorem Plan.execute_iff (p : Plan n) (x : p.Source) (P : Result n → Prop) :
    (∃ z, p.execute x = some z ∧ P z) ↔ p.decoder.ok x = true ∧ P (p.decoder.value x) := by
  unfold Plan.execute
  split <;> simp_all

theorem Plan.failure_mono (p : Plan n) {P Q : Result n → Prop} (h : ∀ z, P z → Q z) :
    p.failure Q ≤ p.failure P := by
  let _ := p.fi
  let _ := p.de
  unfold Plan.failure
  apply Law.prob_mono
  intro x hx
  exact hx.imp_right (mt (h _))

def deterministic (xs : List (Row n)) : Plan n :=
  ⟨Fin 0,inferInstance,inferInstance,0,0,0,⟨fun _ => true,fun _ => ⟨xs,0,0,0⟩⟩⟩

def sampledPlan (xs : List (Row n)) (hv : Valid xs) (z : SeedData n)
    {q : ℕ} (es : Forests n (q+1)) (f h k s : ℕ) (eps : ℚ) : Plan n :=
  let _ := finiteIndex es
  ⟨Index es,finiteIndex es,indexEq es,reps n (s+1),
    wordWidth n f s (Index es) (order xs z).length,(order xs z).length,
    controller xs hv z es f h k s eps⟩

structure Producers (n : ℕ) where
  seed : List (Row n) → ℕ → SeedData n
  forests : List (Row n) → Finset (Key n) → (q : ℕ) → Forests n (q+1)

def reference (n : ℕ) : Producers n := ⟨Reference.exactSeed,Reference.pack⟩

def Producers.plan (p : Producers n) (xs : List (Row n)) (hv : Valid xs)
    (q f h k s : ℕ) (eps : ℚ) : Plan n :=
  if n ≤ q+2 then deterministic xs else
    let z := p.seed xs q
    let es := p.forests xs z.1 q
    sampledPlan xs hv z es f h k s eps

def checked (p : Producers n) (xs : List (Row n)) (q f h k s : ℕ) (eps : ℚ) : Option (Plan n) :=
  if hv : Valid xs then some (p.plan xs hv q f h k s eps) else none

theorem checked_spec (p : Producers n) (xs : List (Row n)) (q f h k s : ℕ) (eps : ℚ) :
    (checked p xs q f h k s eps = none ↔ ¬ Valid xs) ∧
    ∀ hv : Valid xs, checked p xs q f h k s eps = some (p.plan xs hv q f h k s eps) := by
  by_cases hv : Valid xs <;> simp [checked,hv]

def Producers.Correct (p : Producers n) : Prop :=
  ∀ (xs : List (Row n)), Valid xs → ∀ q, q+2 < n →
    let z := p.seed xs q
    seedOK xs q z ∧
      CorrectedVoting.Packing (graph xs) (edgeGraph z.1) (family (p.forests xs z.1 q))

theorem reference_correct (n : ℕ) : (reference n).Correct := by
  intro xs hv q _
  exact ⟨Reference.exact_seedOK hv q,Reference.pack_spec hv (Reference.exact_minimum hv q).2.1⟩

def bitBound (n m s : ℕ) :=
  let B := slotBound n s m (n*n)
  B*(B+n+n*(s+1)+1)

theorem plan_bits (p : Producers n) (xs : List (Row n)) (hv : Valid xs)
    (q f h k s : ℕ) (eps : ℚ) (hbudget : 2*f+h ≤ q+1) :
    (p.plan xs hv q f h k s eps).bits ≤ bitBound n xs.length s := by
  unfold Producers.plan
  split
  · simp [deterministic,Plan.bits]
  · rename_i hn
    let z := p.seed xs q
    let es := p.forests xs z.1 q
    have hq : q+1 ≤ n := by omega
    have hB : slotBound n s xs.length ((q+1)*n) ≤ slotBound n s xs.length (n*n) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq))
    exact (random_budget xs z es f s).trans (Nat.mul_le_mul hB (by omega))

end LightEFTSpanners.Raw
