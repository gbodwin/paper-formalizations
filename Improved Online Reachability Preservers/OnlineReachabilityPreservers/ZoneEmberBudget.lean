import OnlineReachabilityPreservers.ZoneEmberWidth

/-! At the original averages it suffices to cap the degrees with either three quarters of the mass on the given vertices or seven eighths with extra vertices. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ember
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}
variable {a : ℕ} {src : Fin p → List (Fin a)}

def Result (n p k M : ℕ) :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
    (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) k ∧
    M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
    frozenListCaps n p M clean

theorem budget (ss : ∀ i, (src i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before src) (h+4)) (r : Region n p M)
    (hn : 0 < n) (hp : 0 < p) (mass : (∑ i, (src i).length) ≤ M)
    (degree : ∀ v, (occurrences (fun i => (src i).toFinset) v).card ≤ 4*M/n)
    (share : (a ≤ n ∧ 3*M ≤ 4*∑ i, (src i).length) ∨
      (31*a ≤ 39*n ∧ 7*M ≤ 8*∑ i, (src i).length)) : Result n p (h+4) M := by
  obtain ⟨J,_,_,kept,nd,ok,fit,len,deg,upper,bound⟩ :=
    width ss large free r hn hp (by omega) mass
  have tall := r.tall
  have wide := r.wide
  have cap (v) := (deg v).trans (degree v)
  rcases share with ⟨small,good⟩|⟨small,good⟩
  · have room : 1*Fintype.card (Fin a) ≤ 1*n := by simpa
    exact regularization_list_frozen_after_caps_with_ratios_of_mass (half := true) (k := h+4)
      (retention := 64) kept nd ok hn hp (by omega) (by omega) (by decide) (by decide)
      (by decide) (by decide) room fit len cap upper (by omega)
  have room : 31*Fintype.card (Fin a) ≤ 39*n := by simpa
  exact regularization_list_frozen_after_caps_with_ratios_of_mass (half := true) (k := h+4)
    (retention := 64) kept nd ok hn hp (by omega) (by omega) (by decide) (by decide)
    (by decide) (by decide) room fit len cap upper (by omega)

theorem transfer {V : Type} [LinearOrder V] [Fintype V] (paths : Fin p → List V)
    (ss : ∀ i, (paths i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before paths) (h+4)) (r : Region n p M)
    (hn : 0 < n) (hp : 0 < p) (mass : (∑ i, (paths i).length) ≤ M)
    (degree : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ 4*M/n)
    (few : 31*Fintype.card V ≤ 39*n) (share : 7*M ≤ 8*∑ i, (paths i).length) :
    Result n p (h+4) M := by
  obtain ⟨nd,ok,total,deg,_⟩ := relabelListPathsFin_spec (half := true) (k := h+4) paths ss free
  have go : ∀ q, q = p → ∀ f : Fin q → List (Fin (Fintype.card V)),
      (∀ i, (f i).Nodup) → HalfBridgeFree (Before f) (h+4) →
      (∑ i, (f i).length) = (∑ i, (paths i).length) →
      (∀ v, (occurrences (fun i => (f i).toFinset) v).card ≤ 4*M/n) →
      Result n p (h+4) M := by
    rintro _ rfl f nd' ok' eq d
    exact budget nd' large ok' r hn hp (eq.trans_le mass) d (.inr ⟨few,by rw [eq]; exact share⟩)
  exact go _ (Fintype.card_fin p) _ nd ok total (fun v => (deg v).trans_le (degree _))

end OnlineReachabilityPreservers.Detour.Ember
