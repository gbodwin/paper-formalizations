import VFTEmulators.Orders

namespace VFTEmulators
open Finset
open scoped ENNReal

/-- The all-sufficiently-large-orders premise. Only the absence of
short cycles is required. The threshold and density may depend on k. -/
def EventualGirth (k C N₀ : ℕ) : Prop :=
  ∀ N ≥ N₀, ∃ G : Graph (Fin N), girthAbove G (2*k-1) ∧
    N^(k+1) ≤ (C*G.card)^k

/-- One threshold works simultaneously over the entire fault-budget range.
The density constant stays unchanged. -/
theorem theorem_1_3_eventual {k C N₀ : ℕ} (supply : EventualGirth k C N₀)
    (hk : 3 ≤ k) (n : ℕ) (hn : max 6 (4*N₀^2) ≤ n) (f : ℕ) (hf : 1 ≤ f) (hfn : f ≤ n) :
    ∃ B : Graph (Fin n), ∀ H : Graph (Fin n), Emulator B H unitW f (2*k-1) →
      n^(2*(k+1))*f^(k-1) ≤ (64*k*C*H.card)^(2*k) := by
  obtain ⟨hn6,h0⟩ := max_le_iff.mp hn
  obtain ⟨m,hp,hm,sq,ms⟩ := square_scale hn6 hf hfn
  have bound : N₀ ≤ n/m := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    have le : (N₀*m)^2 ≤ n^2 := by
      calc
        _ = N₀^2*(m*m) := by ring
        _ ≤ N₀^2*(4*n) := Nat.mul_le_mul_left _ (ms.trans (Nat.mul_le_mul_left _ hfn))
        _ = 4*N₀^2*n := by ring
        _ ≤ n^2 := by rw [pow_two n]; exact Nat.mul_le_mul_right _ h0
    exact le_of_not_gt fun h => (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).not_ge le
  obtain ⟨G,hg,hc⟩ := supply _ bound
  exact lower_at_order (G := G) hk hp hm sq ms (by simp) hg hc

/-- A single edge handles the finitely many small supply orders. -/
theorem EventualGirth.supply {k C N₀ : ℕ} (g : EventualGirth k C N₀) (hk : 3 ≤ k) :
    Supply k (max C (N₀^2)) := by
  intro N hN
  by_cases big : N₀ ≤ N
  · obtain ⟨G,hg,hc⟩ := g N big
    exact ⟨Fin N,inferInstance,inferInstance,by simp,G,hg,
      hc.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (le_max_left ..)) _)⟩
  let G : Graph Bool := {s(false,true)}
  refine ⟨Bool,inferInstance,inferInstance,by simpa using hN,G,?_,?_⟩
  · intro x y e
    have eq : G = {s(x,y)} := by rw [show s(x,y) = s(false,true) from mem_singleton.mp e]
    have ne : x ≠ y := by intro same; subst y; cases x <;> simp [G] at e
    rw [eq,erase_singleton]
    refine ⟨ne,lt_of_lt_of_le (ENNReal.natCast_lt_top _) ?_⟩
    apply le_dist
    intro a r
    cases r with
    | nil => contradiction
    | cons _ adj _ => exact (notMem_empty _ adj.2).elim
  have size : G.card = 1 := card_singleton _
  rw [size,mul_one]
  calc
    _ ≤ N₀^(k+1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ N₀^(2*k) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (N₀^2)^k := pow_mul ..
    _ ≤ _ := Nat.pow_le_pow_left (le_max_right ..) _

theorem theorem_1_3_all_orders {n f k C N₀ : ℕ} (g : EventualGirth k C N₀)
    (hk : 3 ≤ k) (hn : 6 ≤ n) (hf : 1 ≤ f) (hfn : f ≤ n) :
    ∃ B : Graph (Fin n), ∀ H : Graph (Fin n), Emulator B H unitW f (2*k-1) →
      n^(2*(k+1))*f^(k-1) ≤ (64*k*max C (N₀^2)*H.card)^(2*k) :=
  theorem_1_3_of_supply (g.supply hk) hk hn hf hfn

/-- All sufficiently large exact orders with girth at least 2k+2.
For each edge, every replacement route has more than 2k edges. -/
def AllOrdersGirth (k C N₀ : ℕ) : Prop :=
  ∀ N ≥ N₀, ∃ G : Graph (Fin N), girthAbove G (2*k) ∧
    N^(k+1) ≤ (C*G.card)^k

theorem AllOrdersGirth.usable {k C N₀ : ℕ} (g : AllOrdersGirth k C N₀) :
    EventualGirth k C N₀ := by
  intro N hn
  obtain ⟨G,high,dense⟩ := g N hn
  refine ⟨G,?_,dense⟩
  intro x y e
  obtain ⟨ne,h⟩ := high x y e
  exact ⟨ne,lt_of_le_of_lt (by exact_mod_cast (Nat.sub_le (2*k) 1)) h⟩

/-- Both the asymptotic conclusion and the finite-order version under the
all-orders premise. The threshold is uniform in the fault budget. -/
theorem theorem_1_3 {k C N₀ : ℕ} (g : AllOrdersGirth k C N₀) (hk : 3 ≤ k) :
    (∀ n ≥ max 6 (4*N₀^2), ∀ f, 1 ≤ f → f ≤ n →
      ∃ B : Graph (Fin n), ∀ H : Graph (Fin n), Emulator B H unitW f (2*k-1) →
        n^(2*(k+1))*f^(k-1) ≤ (64*k*C*H.card)^(2*k)) ∧
    (∀ n ≥ 6, ∀ f, 1 ≤ f → f ≤ n →
      ∃ B : Graph (Fin n), ∀ H : Graph (Fin n), Emulator B H unitW f (2*k-1) →
        n^(2*(k+1))*f^(k-1) ≤ (64*k*max C (N₀^2)*H.card)^(2*k)) :=
  ⟨theorem_1_3_eventual g.usable hk,
   fun _ hn _ hf hfn => theorem_1_3_all_orders g.usable hk hn hf hfn⟩

end VFTEmulators
