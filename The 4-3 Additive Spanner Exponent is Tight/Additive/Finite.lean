import Additive.Gap
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

namespace AdditiveLB
variable {V P : Type} {k : ℕ} (B : Base V P k)
open SimpleGraph

/-- Only enabled turns of a subgraph are needed to cover all its edges. -/
def used (H : SimpleGraph (Node V P k)) : Set (P × P) :=
  {r | ∃ a b : Arc V P k, H.Adj (right a) (left b) ∧ tag a b = r}

theorem coverage {H : SimpleGraph (Node V P k)} (h : H ≤ graph B Set.univ) :
    H ≤ graph B (used H) := by
  have upgrade {x y} (e : H.Adj x y) (l : Link B Set.univ x y) : Link B (used H) x y := by
    cases l with
    | step _ _ e t => exact .step _ _ e t
    | start _ _ g => exact .start _ _ g
    | finish _ _ g => exact .finish _ _ g
    | turn a b t _ => exact .turn a b t ⟨a,b,e,rfl⟩
  intro x y e
  exact ⟨e.ne,(h e).2.imp (upgrade e) (upgrade e.symm)⟩

theorem bill [Finite V] [Finite P] (H : SimpleGraph (Node V P k))
    (all : ∀ r, r ∈ used H) : Nat.card P ^ 2 ≤ Nat.card H.edgeSet := by
  unfold used at all
  change ∀ r, ∃ a b, H.Adj (right a) (left b) ∧ tag a b = r at all
  choose a b e t using all
  let f : P × P → H.edgeSet := fun r ↦ ⟨s(right (a r),left (b r)),e r⟩
  rw [sq,← Nat.card_prod]
  apply Nat.card_le_card_of_injective f
  intro r u eq
  rcases Sym2.eq_iff.mp (congrArg Subtype.val eq) with ⟨ha,hb⟩|⟨ha,_⟩
  · have ta : a r = a u := congrArg Prod.fst ha
    have tb : b r = b u := congrArg Prod.fst hb
    exact (t r).symm.trans ((congrArg₂ tag ta tb).trans (t u))
  · exact absurd ha (apart _ _)

/-- Finite form of Theorems 1 and 4. The witness has finite original distance. -/
theorem spanner [Finite V] [Finite P] (hk : 0 < k) (H : SimpleGraph (Node V P k))
    (h : H ≤ graph B Set.univ) (small : Nat.card H.edgeSet < Nat.card P ^ 2) :
    ∃ x y, (graph B Set.univ).edist x y ≤ ↑(cost k) ∧
      ↑(cost k + (2*k-1)) ≤ H.edist x y := by
  obtain ⟨r,off⟩ : ∃ r, r ∉ used H := by
    by_contra! all
    exact small.not_ge (bill H all)
  exact ⟨_,_,cheap B r Set.univ hk (Set.mem_univ r),
    (expensive B r (used H) hk off).trans (edist_anti (coverage B h))⟩

/-- Decoder output 'none' represents infinity. Require two-sided accuracy for
finite distances, and the correct answer on unreachable pairs. -/
def Accurate {W : Type} (G : SimpleGraph W) (answer : W → W → Option ℝ) (e : ℝ) : Prop :=
  ∀ x y, match answer x y with
  | none => G.edist x y = ⊤
  | some z => ∃ n : ℕ, G.edist x y = ↑n ∧ z ≤ n + e ∧ (n : ℝ) ≤ z + e

/-- Any variable length messages of at most b bits, including the empty one. -/
abbrev Bits (b : ℕ) := Σ i : Fin (b+1), Fin i.val → Bool

theorem count (b : ℕ) : Fintype.card (Bits b) + 1 = 2^(b+1) := by
  have s (n : ℕ) : (∑ i : Fin n, 2^i.val) + 1 = (2 : ℕ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,pow_succ]
      omega
  simpa [Bits,Fintype.card_sigma,Fintype.card_fun] using s (b+1)

include B
/-- Information bound for arbitrary code alphabets. -/
theorem compression [Fintype P] (hk : 0 < k) {C : Type} [Fintype C]
    (encode : SimpleGraph (Node V P k) → C)
    (decode : C → Node V P k → Node V P k → Option ℝ)
    (e : ℝ) (small : 2*e < ((2*k-1 : ℕ) : ℝ))
    (ok : ∀ G, Accurate G (decode (encode G)) e) :
    2^(Fintype.card P ^ 2) ≤ Fintype.card C := by
  let f (M : Set (P × P)) := encode (graph B M)
  have sub (M N : Set (P × P)) (eq : f M = f N) : M ⊆ N := by
    intro r on
    by_contra off
    have h := cheap B r M hk on
    have l := expensive B r N hk off
    have m := ok (graph B M) (src B r hk) (tgt B r hk)
    have n := ok (graph B N) (src B r hk) (tgt B r hk)
    unfold f at eq
    rw [eq] at m
    cases ans : decode (encode (graph B N)) (src B r hk) (tgt B r hk) with
    | none =>
      simp only [ans] at m
      rw [m] at h
      simp at h
    | some z =>
      simp only [ans] at m n
      obtain ⟨i,hi,mi,_⟩ := m
      obtain ⟨j,hj,_,nj⟩ := n
      rw [hi,ENat.natCast_le_natCast] at h
      rw [hj,ENat.natCast_le_natCast] at l
      have g : (i : ℝ) + ((2*k-1 : ℕ) : ℝ) ≤ j := by exact_mod_cast (by omega : i + (2*k-1) ≤ j)
      linarith
  have inj : Function.Injective f := fun _ _ eq ↦ Set.Subset.antisymm (sub _ _ eq) (sub _ _ eq.symm)
  simpa [Fintype.card_set,Fintype.card_prod,sq] using Fintype.card_le_of_injective f inj

theorem bits_lower [Fintype P] (hk : 0 < k) (b : ℕ)
    (encode : SimpleGraph (Node V P k) → Bits b)
    (decode : Bits b → Node V P k → Node V P k → Option ℝ)
    (e : ℝ) (small : 2*e < ((2*k-1 : ℕ) : ℝ))
    (ok : ∀ G, Accurate G (decode (encode G)) e) :
    Fintype.card P ^ 2 ≤ b := by
  have lo := compression B hk encode decode e small ok
  by_contra! h
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) (show b+1 ≤ Fintype.card P ^ 2 from h)
  have := count b
  omega
end AdditiveLB
