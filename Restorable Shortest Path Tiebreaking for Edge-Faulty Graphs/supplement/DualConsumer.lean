import RestorableShortestPaths.ShortCount
import RestorableShortestPaths.ExactOrderLower
import RestorableShortestPaths.CycleFourGraph

namespace Recheck
open RestorableShortestPaths

-- Reuse the previous independent checker's unordered fault model.
variable {V : Type} {G H : Graph V}
def broken (G : Graph V) (F : Finset (Sym2 V)) : Graph V where
  adj x y := G.adj x y ∧ s(x,y) ∉ F
  symm := by
    intro x y h
    exact ⟨G.symm h.1,by simpa only [Sym2.eq_swap] using h.2⟩
  loopless := by intro x h; exact G.loopless h.1

def SetPreserves (G H : Graph V) (S : Finset V) (f : Nat) :=
  Subgraph H G ∧
  ∀ (F : Finset (Sym2 V)), (∀ x y, s(x,y) ∈ F → G.adj x y) → F.card ≤ f →
    ∀ s ∈ S, ∀ t, distance (broken H F) s t = distance (broken G F) s t

variable [DecidableEq V]
def failures (L : Route V) := (L.map undirected).toFinset

theorem remove (G : Graph V) (L : Route V) : broken G (failures L) = G.without L := by
  ext x y
  change G.adj x y ∧ undirected (x,y) ∉ (L.map undirected).toFinset ↔ _
  rw [Graph.without_adj]
  apply and_congr_right'
  simp only [List.mem_toFinset,List.mem_map,not_exists,not_and]
  exact forall_congr' fun a => forall_congr' fun _ => not_congr (undirected_eq (a := a) (b := (x,y)))

theorem transport [Fintype V] {S : Finset V} {f : Nat} (h : SetPreserves G H S f) :
    Preserver G H S Finset.univ f := by
  refine ⟨h.1,?_⟩
  intro L hL hb s hs t _
  have hv (x y : V) (hm : s(x,y) ∈ failures L) : G.adj x y := by
    obtain ⟨a,ha,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact sameEdge_adj (e := (x,y)) (undirected_eq.mp he) (hL _ ha)
  have hc : (failures L).card ≤ f := by
    apply (List.toFinset_card_le (L.map undirected)).trans
    simpa using hb
  simpa only [remove] using h.2 _ hv hc s hs t


theorem toSets [Fintype V] {S : Finset V} {f : Nat}
    (h : Preserver G H S Finset.univ f) : SetPreserves G H S f := by
  classical
  refine ⟨h.1,?_⟩
  intro F adj cap s hs t
  have onto : Function.Surjective (undirected : Arc V → Sym2 V) := Sym2.mk_surjective
  choose rep hr using onto
  let L := F.toList.map rep
  have eq : failures L = F := by
    ext e
    simp [L,failures,Function.comp_def,hr]
  have valid : Valid G L := by
    intro a ha
    apply adj
    rw [←eq]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have hl : L.length ≤ f := by simpa [L] using cap
  rw [←eq,remove,remove]
  exact h.2 _ valid hl s hs t (Finset.mem_univ _)

theorem sharpUpper [Fintype V] (G : Graph V) (S : Finset V) :
    ∃ H, SetPreserves G H S 2 ∧
      (edges H).card ^ 3 ≤ 3796416 * Fintype.card V ^ 5 * S.card := by
  obtain ⟨H,pr,h⟩ := theorem25_upper G S
  exact ⟨H,toSets pr,h⟩

theorem sharpLower (n σ : Nat) (hn : 2 ≤ n) (hs : 1 ≤ σ) (le : σ ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : Graph W) (S : Finset W),
      Fintype.card W = n ∧ S.card = σ ∧ ∀ H, SetPreserves G H S 2 →
        n^5*σ ≤ (1240*(edges H).card)^3 := by
  obtain ⟨W,fin,de,G,S,hg,sc,prop⟩ := PreserverLower.lower_every_order hn hs le 2
  exact ⟨W,fin,de,G,S,hg,sc,fun H h => prop H (transport h)⟩

theorem singleLower (n σ : Nat) (hn : 2 ≤ n) (hs : 1 ≤ σ) (le : σ ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : Graph W) (S : Finset W),
      Fintype.card W = n ∧ S.card = σ ∧ ∀ H, SetPreserves G H S 1 →
        n^3*σ ≤ (312*(edges H).card)^2 := by
  obtain ⟨W,fin,de,G,S,hg,sc,prop⟩ := PreserverLower.lower_every_order hn hs le 1
  exact ⟨W,fin,de,G,S,hg,sc,fun H h => prop H (transport h)⟩

#print axioms sharpUpper
#print axioms sharpLower
#print axioms singleLower
#print axioms CycleFour.theorem37_graph
#print axioms theorem25_upper
#check theorem25_upper
#check PreserverLower.lower_every_order
end Recheck
