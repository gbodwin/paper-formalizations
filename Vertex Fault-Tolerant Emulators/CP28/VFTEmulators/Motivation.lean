import VFTEmulators.EventualGirth
import VFTEmulators.Incidence
import VFTEmulators.Isolation
import VFTEmulators.Partition
import VFTEmulators.Cases

namespace VFTEmulators
open Finset
open scoped ENNReal
variable {V : Type} {G H : Graph V} {x y : V} {F : Finset V}
  {f t : ℕ} {w price : Weight V}

/-- A price that never contracts must dominate every surviving input distance. -/
theorem fixed_price_lower
    (safe : UnderFaults f fun A u v => dist G w A u v ≤ dist H price A u v)
    (edgeH : Adj H x y) (small : F.card ≤ f) (hx : x ∉ F) (hy : y ∉ F) :
    dist G w F x y ≤ price x y :=
  (safe _ small _ _ hx hy).trans (edge price hx hy edgeH)

/-- Within one fault scenario canonical prices can only improve an upper bound. -/
theorem canonical_prices (safe : UnderFaults f fun A u v => dist G w A u v ≤ dist H price A u v)
    (small : F.card ≤ f) : cost G H w F x y ≤ dist H price F x y := by
  apply le_dist
  intro c p
  induction p with
  | nil h => exact (self _ _ h).le
  | @cons u v z _ hu e p ih =>
    exact (tri H (dist G w F) F u v z).trans
      (add_le_add ((edge _ hu p.start e).trans (fixed_price_lower safe e small hu p.start)) ih)

theorem fixed_price_cut (safe : UnderFaults f fun A u v => dist G w A u v ≤ dist H price A u v)
    (edgeH : Adj H x y) (small : F.card ≤ f) (hx : x ∉ F) (hy : y ∉ F)
    (cut : ∀ z, Adj G x z → z ∈ F) : price x y = ∞ := by
  apply top_unique
  apply le_trans _ (fixed_price_lower safe edgeH small hx hy)
  apply le_dist
  intro a r
  cases r with
  | nil => exact (edgeH.1 rfl).elim
  | cons _ e p => exact (p.start (cut _ e)).elim

/-- The three-node example, allowing any graph whose only neighbor of x is z. -/
theorem three_node_price {z : V}
    (safe : UnderFaults f fun A u v => dist G w A u v ≤ dist H price A u v)
    (edgeH : Adj H x y) (one : 1 ≤ f) (left : Adj G x z) (right : Adj G z y)
    (only : ∀ a, Adj G x a → a = z) : price x y = ∞ := by
  classical
  exact fixed_price_cut (F := {z}) safe edgeH (by simpa using one)
    (by simpa using left.1) (by simpa using Ne.symm right.1) (fun a h => mem_singleton.mpr (only a h))

variable [DecidableEq V] [Fintype V]

/-- Failing all neighbors of x in H must also isolate x in G. -/
theorem neighborhood_forced (em : Emulator G H w f t)
    (finite : ∀ a b, Adj G a b → w a b < ∞) (h : (nbr H x).card ≤ f) :
    nbr G x ⊆ nbr H x := by
  intro y g
  by_contra out
  have e := mem_nbr.mp g
  have hx : x ∉ nbr H x := fun a => (mem_nbr.mp a).1 rfl
  have fin : cost G H w (nbr H x) x y < ∞ := by
    have q := (em _ h x y hx out).2
    exact lt_of_le_of_lt q (ENNReal.mul_lt_top (by simp)
      ((edge w hx out e).trans_lt (finite x y e)))
  have cut : ∞ ≤ cost G H w (nbr H x) x y := by
    apply le_dist
    intro a r
    cases r with
    | nil => exact (e.1 rfl).elim
    | cons _ a p => exact (p.start (mem_nbr.mpr a)).elim
  exact fin.not_ge cut

/-- The folklore lower bound at L269–270, also valid for minimum degree f. -/
theorem regular_lower (em : Emulator G H w f t)
    (finite : ∀ a b, Adj G a b → w a b < ∞) (deg : ∀ x, f ≤ (nbr G x).card) :
    Fintype.card V * f ≤ 2 * H.card := by
  have k (x : V) : f ≤ (incidentList H.toList x).length := by
    have h : f ≤ (nbr H x).card := by
      by_cases small : (nbr H x).card ≤ f
      · exact (deg x).trans (card_le_card (neighborhood_forced em finite small))
      omega
    apply h.trans
    let φ : V → Sym2 V := fun a => s(x,a)
    have inj : Function.Injective φ := by
      intro a b eq
      rcases Sym2.eq_iff.mp eq with e|e
      · exact e.2
      exact e.2.trans e.1
    rw [← card_image_of_injective _ inj]
    apply le_trans _ (List.toFinset_card_le _)
    apply card_le_card
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨mem_toList.mpr (mem_nbr.mp hy).2,by simp [φ]⟩)
  have u := sum_le_sum (s := univ) fun x _ => k x
  simpa using u.trans (degree_sum H.toList (nodup_toList _))

theorem additive_two_lower {n : ℕ} (hn : 2 ≤ n) (hf : 0 < f) (hfn : f ≤ n) :
    ∃ B : Graph (Fin n), ∀ H : Graph (Fin n), Additive B H f 2 → f*n^3 ≤ (3360*H.card)^2 := by
  obtain ⟨B,_,h⟩ := theorem_1_2 hn hf hfn
  exact ⟨B,fun H a => h H (additive_to_multiplier a)⟩

theorem additive_four_lower {n C N₀ : ℕ} (g : AllOrdersGirth 3 C N₀)
    (hn : max 6 (4*N₀^2) ≤ n) (hf : 1 ≤ f) (hfn : f ≤ n) :
    ∃ B : Graph (Fin n), ∀ H : Graph (Fin n), Additive B H f 4 →
      n^8*f^2 ≤ (192*C*H.card)^6 := by
  obtain ⟨B,h⟩ := (theorem_1_3 g le_rfl).1 n hn f hf hfn
  exact ⟨B,fun H a => h H (additive_to_multiplier a)⟩

end VFTEmulators
