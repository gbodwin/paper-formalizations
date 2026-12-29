import Unlayered.OwnMoves
namespace Unlayered.Product.Config
open Grid SimpleGraph Finset
open scoped Classical
noncomputable section
variable (C : Config)

/-- Restore every inner edge in every copy before pruning to routes. -/
def copiesGraph := fromRel fun u v : C.Node =>
  ∃ (o : C.O) (s t : C.I), u = C.inside o s ∧ v = C.inside o t ∧ C.innerGraph.Adj s t

def full := C.product ⊔ C.copiesGraph

theorem sub_full : C.product ≤ C.full := le_sup_left

theorem each_copy (o : C.O) {s t : C.I} (h : C.innerGraph.Adj s t) :
    C.full.Adj (C.inside o s) (C.inside o t) := by
  apply (sup_adj ..).mpr
  exact .inr ((fromRel_adj ..).mpr ⟨fun he => h.ne (Prod.mk.inj (Sum.inl.inj he)).2,
    .inl ⟨o,s,t,rfl,rfl,h⟩⟩)

theorem new_edge {u v : C.Node} (h : C.full.Adj u v) (hn : ¬ C.product.Adj u v) :
    ∃ (o : C.O) (s t : C.I), u = C.inside o s ∧ v = C.inside o t ∧ C.innerGraph.Adj s t := by
  rcases ((fromRel_adj ..).mp (((sup_adj ..).mp h).resolve_left hn)).2 with h'|h'
  · exact h'
  obtain ⟨o,s,t,hv,hu,e⟩ := h'
  exact ⟨o,t,s,hu,hv,e.symm⟩

/-- Retain all copies and exactly the subdivision vertices incident to edges. -/
def active : Set C.Node := {u | C.Core u ∨ u ∈ C.product.support}
abbrev Live := ↥C.active
def original := C.full.induce C.active
def pruned := C.product.induce C.active

theorem restored : C.pruned ≤ C.original := fun _ _ e => C.sub_full e

theorem full_support : C.full.support ⊆ C.active := by
  intro u hu
  obtain ⟨v,he⟩ := (C.full.mem_support).mp hu
  by_cases hn : C.product.Adj u v
  · exact .inr ((C.product.mem_support).mpr ⟨v,hn⟩)
  obtain ⟨o,s,t,h,_⟩ := C.new_edge he hn
  exact .inl ⟨o,s,h⟩

theorem induce_count {V : Type} [Fintype V] {G : SimpleGraph V} {S : Set V}
    (h : G.support ⊆ S) : (edges (G.induce S)).card = (edges G).card := by
  unfold edges
  convert card_edgeFinset_induce_of_support_subset h using 2
  congr 1

theorem original_count : (edges C.original).card = (edges C.full).card := by
  exact induce_count C.full_support

theorem pruned_count : (edges C.pruned).card = (edges C.product).card := by
  exact induce_count (G := C.product) (S := C.active) (fun _ h => .inr h)

theorem live_bounds : C.ow*C.oh*(C.iw*C.ih) ≤ Fintype.card C.Live ∧
    Fintype.card C.Live ≤ Fintype.card C.Node := by
  let f : C.O × C.I → C.Live := fun z => ⟨.inl z,.inl ⟨z.1,z.2,rfl⟩⟩
  have hf : Function.Injective f := fun _ _ he => Sum.inl.inj (congrArg Subtype.val he)
  have hh := Fintype.card_le_of_injective _ hf
  rw [Fintype.card_prod,Grid.size,Grid.size] at hh
  exact ⟨hh,Fintype.card_subtype_le _⟩

def livePort (a : C.Demand) (i : ℕ) : C.Live := ⟨C.port a i,.inl (C.mark_core (C.port_mark a i))⟩
def livePair (a : C.Demand) := (C.livePort a 0,C.livePort a (len C.ho a))
def liveDemands := univ.image C.livePair

theorem live_inj : Function.Injective C.livePair := by
  intro a b h
  exact C.pair_injective (congrArg (fun p : C.Live × C.Live => (p.1.val,p.2.val)) h)

theorem live_pairs : C.liveDemands.card = C.ro/2*(C.oh/2)*C.outer.card := by
  rw [liveDemands,card_image_of_injective _ C.live_inj,card_univ,Grid.count C.ho]

end
end Unlayered.Product.Config
