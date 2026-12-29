import Directed.Construct

namespace Directed.Program
open Finset

def slots (n : ℕ) := depth n * (2*(depth n ^ 2 + 1)) * n^2
def Seed (n : ℕ) := Fin (depth n) → Fin (2*(depth n ^ 2 + 1)) → Fin (n^2) → Bool

theorem depth_limit (n : ℕ) : depth n ≤ n+1 :=
  Nat.find_min' _ ⟨by omega,(Nat.lt_two_pow_self (n := n)).le.trans
    (Nat.pow_le_pow_right (by decide) (by nlinarith))⟩

theorem slots_bound (n : ℕ) : slots n ≤ 4*(n+1)^5 := by
  have h := depth_limit n
  have h1 : depth n ^ 2 + 1 ≤ 2*(n+1)^2 := by nlinarith
  calc
    _ ≤ (n+1) * (2*(2*(n+1)^2)) * (n+1)^2 := by unfold slots; gcongr; omega
    _ = _ := by ring

def expand {n : ℕ} (b : Seed n) : Tape := fun i j k =>
  if hi : i < depth n then
    if hj : j < 2*(depth n ^ 2 + 1) then
      if hk : k < n^2 then b ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ else false
    else false
  else false

variable {V J K : Type} [Fintype V] [LinearOrder V] [Fintype J] [LinearOrder J]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {G : V → V → Prop} [DecidableRel G] {U : Finset V} {w d : J → V → K} {M : K}

omit [IsStrictOrderedRing K] in
theorem block_eq {a b : ℕ → Bool} (q n : ℕ) (H : Finset (V × V)) (he : ∀ k < n, a k = b k) :
    block U w d M a q n H = block U w d M b q n H := by
  induction n generalizing H with
  | zero => rfl
  | succ n ih =>
    simp only [block,he n (by omega),ih _ (fun k hk => he k (by omega))]

omit [IsStrictOrderedRing K] in
theorem sweep_eq {a b : ℕ → ℕ → Bool} (l : ℕ) (H : Finset (V × V))
    (he : ∀ j < l, ∀ k < (Fintype.card V)^2, a j k = b j k) :
    sweep U w d M a l H = sweep U w d M b l H := by
  induction l generalizing H with
  | zero => rfl
  | succ l ih =>
    have hn : H.card ≤ Fintype.card V ^ 2 := by
      simpa [Fintype.card_prod,sq] using card_le_univ H
    have e := block_eq (U := U) (w := w) (d := d) (M := M) H.card H.card H
      (fun k hk => he l (by omega) k (hk.trans_le hn))
    simp only [sweep,e,ih _ (fun j hj => he j (by omega))]

omit [IsStrictOrderedRing K] in
theorem loop_eq {a b : Tape} (pair : J → V × V) (ε F : K) (D m : ℕ)
    (he : ∀ i < m, ∀ j < 2*(D+1), ∀ k < (Fintype.card V)^2, a i j k = b i j k) (B : K) :
    loop G pair ε F D a m U w B = loop G pair ε F D b m U w B := by
  induction m generalizing U w B with
  | zero => rfl
  | succ m ih =>
    have e : one G pair U w B ε F D (a m) = one G pair U w B ε F D (b m) := by
      unfold one pruned
      simp only [sweep_eq _ _ (he m (by omega))]
    simp only [loop,e,ih (fun i hi => he i (by omega))]

omit [IsStrictOrderedRing K] in
theorem restricted (G : V → V → Prop) [DecidableRel G] (L : K) (a : Tape) :
    ∃ b : Seed (Fintype.card V), cut G L a = cut G L (expand b) := by
  let b : Seed (Fintype.card V) := fun i j k => a i.val j.val k.val
  refine ⟨b,?_⟩
  unfold cut construct compute
  simp only
  split
  · have hm := depth_pos (Fintype.card V)
    by_cases e : 0 < Fintype.card V
    · simp [smallCut,expand,b,e,show 0 < depth (Fintype.card V) by omega]
    · simp [smallCut,e]
  congr 1
  apply loop_eq
  intro i hi j hj k hk
  simp [expand,hi,hj,hk,b]

open scoped Classical in
/-- Arbitrary finite mixtures of tapes succeed with probability one. -/
theorem randomized [FloorSemiring K] {Ω : Type} [Fintype Ω] (μ : Ω → K)
    (_hμ : ∀ x, 0 ≤ μ x) (total : ∑ x, μ x = 1)
    (G : V → V → Prop) [DecidableRel G] (L : K) (hl : 1 ≤ L)
    (hn : L ≤ (Fintype.card V:K)) (b : Ω → Seed (Fintype.card V)) :
    let event := fun x =>
      let Y := cut G L (expand (b x))
      Transversal G L Y ∧ (Y.card:K)^2 ≤ ((Fintype.card V:K)/L)^3 *
        ((2:K)^(45*depth (Fintype.card V)))^2
    ∑ x, (if event x then μ x else 0) = 1 := by
  intro event
  have h (x) : event x := cut_spec _ _ hl hn
  simpa only [h,↓reduceIte] using total
end Directed.Program
