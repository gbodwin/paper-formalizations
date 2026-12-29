import GreedyShortcuts.SCCQuotient
import GreedyShortcuts.SCCLift

/-! Instantiate the representative-star reduction on the mathematical
mutual-reachability quotient. -/
namespace GreedyShortcuts.SCCQuotient

open Finset SimpleGraph DirectedPaths
open LinearDistancePreservers.ConsistentTiebreaking
variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def model (G : V → V → Prop) : SCCLift.Condensation G (Component G) where
  project := component G
  representative := representative G
  project_representative := Quotient.out_eq
  representative_mutual := representative_mutual G
  project_of_mutual := fun huv hvu => Quotient.sound ⟨huv,hvu⟩

noncomputable def stars (G : V → V → Prop) : Finset (V × V) := (model G).stars

theorem stars_legal (G : V → V → Prop) : stars G ⊆ candidates G :=
  (model G).stars_legal

theorem stars_card (G : V → V → Prop) : (stars G).card ≤ 2*Fintype.card V :=
  (model G).stars_card

theorem to_representative (G : V → V → Prop) (v : V) :
    ∃ p : DWalk v (representative G (component G v)),Allowed (augment G (stars G)) p ∧ p.length ≤ 1 :=
  (model G).to_representative v

theorem from_representative (G : V → V → Prop) (v : V) :
    ∃ p : DWalk (representative G (component G v)) v,Allowed (augment G (stars G)) p ∧ p.length ≤ 1 :=
  (model G).from_representative v

theorem edge_three_hops (G : V → V → Prop) {a b : Component G} (hab : graph G a b) :
    ∃ p : DWalk (representative G a) (representative G b),
      Allowed (augment G (stars G)) p ∧ p.length ≤ 3 :=
  (model G).edge_three_hops hab

noncomputable def lifted (G : V → V → Prop) (J : Finset (Component G × Component G)) : Finset (V × V) :=
  (model G).lifted J

theorem mapped_legal (G : V → V → Prop) {J : Finset (Component G × Component G)}
    (hJ : J ⊆ candidates (graph G)) : DirectedMap.edges (representative G) J ⊆ candidates G :=
  (model G).mapped_legal hJ

theorem lifted_legal (G : V → V → Prop) {J : Finset (Component G × Component G)}
    (hJ : J ⊆ candidates (graph G)) : lifted G J ⊆ candidates G :=
  (model G).lifted_legal hJ

theorem lifted_card (G : V → V → Prop) (J : Finset (Component G × Component G)) :
    (lifted G J).card ≤ 2*Fintype.card V + J.card :=
  (model G).lifted_card J

theorem augment_star_mono (G : V → V → Prop) (J : Finset (Component G × Component G)) (u v : V) :
    augment G (stars G) u v → augment G (lifted G J) u v :=
  (model G).augment_star_mono J u v

theorem augmented_edge_three_hops (G : V → V → Prop) (J : Finset (Component G × Component G))
    {a b : Component G} (hab : augment (graph G) J a b) :
    ∃ p : DWalk (representative G a) (representative G b),
      Allowed (augment G (lifted G J)) p ∧ p.length ≤ 3 :=
  (model G).augmented_edge_three_hops J hab

/-- Quantitative reachability lifting through the actual SCC graph. -/
theorem lifted_hop_bound (G : V → V → Prop) (J : Finset (Component G × Component G))
    (β : ℕ) (hβ : ∀ a b,Reachable (graph G) a b → hopDist (augment (graph G) J) a b ≤ β)
    {s t : V} (hr : Reachable G s t) : hopDist (augment G (lifted G J)) s t ≤ 3*β+2 :=
  (model G).lifted_hop_bound J β hβ hr

end GreedyShortcuts.SCCQuotient
