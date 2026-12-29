import ReachabilityPreservers.Hitting
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.BigOperators

namespace ReachabilityPreservers
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V]
variable {G H P : Graph V}

variable [Fintype V]

def Universal (V : Type*) [Fintype V] (m s R : ℕ) : Prop :=
  ∀ (G P : Graph V) (S : Finset V), P.card = m → S.card = s → (∀ p ∈ P, p.1 ∈ S) →
    ∃ H, Preserves G H P ∧ H.card ≤ R

omit [DecidableEq V] in
theorem universal_exists (V : Type*) [Fintype V] (m s : ℕ) :
    ∃ R, Universal V m s R :=
  ⟨Fintype.card (V × V),fun G _ _ _ _ _ => ⟨G,⟨by rfl,fun _ _ => id⟩,card_le_univ _⟩⟩

open scoped Classical in
noncomputable def RP (V : Type*) [Fintype V] (m s : ℕ) :=
  Nat.find (universal_exists V m s)

omit [DecidableEq V] in
theorem rp_spec (m s : ℕ) : Universal V m s (RP V m s) :=
  Nat.find_spec (universal_exists V m s)

omit [DecidableEq V] in
theorem rp_le {m s R : ℕ} (h : Universal V m s R) : RP V m s ≤ R :=
  Nat.find_min' (universal_exists V m s) h

omit [DecidableEq V] in
theorem rp_one (m s : ℕ) : RP V m s ≤ 3 * Fintype.card V + Nat.sqrt (Fintype.card V * (m*s)) := by
  classical
  apply rp_le
  intro G P S a b src
  rw [← a,← b]
  exact theorem_one G P S src

omit [DecidableEq V] in
theorem rp_two (m s k : ℕ) (hi : Fintype.card V * m < (k+1)^3) :
    RP V m s ≤ 6 * Fintype.card V + 3 * (k+1)^2 := by
  classical
  apply rp_le
  intro G P S a _ _
  obtain ⟨H,p,h⟩ := minimal_exists G P
  exact ⟨H,p,theorem_two_minimal h k (a.symm ▸ hi)⟩

theorem blocked_le (G P : Graph V) (S : Finset V) (src : ∀ p ∈ P, p.1 ∈ S) :
    (blocked G P).card ≤ RP V P.card S.card := by
  obtain ⟨H,p,h⟩ := rp_spec _ _ G P S rfl rfl src
  exact (card_le_card (blocked_sub p)).trans h

theorem minimal_rp (h : Minimal G P) (S : Finset V) (src : ∀ p ∈ P, p.1 ∈ S) :
    G.card ≤ RP V P.card S.card := by
  apply le_trans _ (blocked_le G P S src)
  refine card_le_card fun e he => mem_blocked.mpr ⟨he,fun u => ?_⟩
  obtain ⟨z,p,r⟩ := h e he
  exact r.2 (u.2 z p r.1)

end ReachabilityPreservers
