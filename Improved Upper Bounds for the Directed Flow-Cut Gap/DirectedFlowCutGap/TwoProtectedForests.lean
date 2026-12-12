import DirectedFlowCutGap.ProtectedForest

/-! Two forests preserve every arc internal to a strongly connected class. -/
namespace DirectedFlowCutGap.TwoProtectedForests

open ForbiddenReach (keep Covers)
open ProtectedForest (Goes widen forest)
variable {V : Type} [DecidableEq V]

def opposite (G : Digraph V) : Digraph V where
  Adj s t := G.Adj t s

def turn (C : Finset (V × V)) := C.image Prod.swap

theorem mem_turn (C : Finset (V × V)) (s t : V) :
    (s,t) ∈ turn C ↔ (t,s) ∈ C := by
  constructor
  · intro h
    obtain ⟨e,he,same⟩ := Finset.mem_image.mp h
    rw [← show (s,t).swap = (t,s) from rfl,← same,Prod.swap_swap]
    exact he
  · exact fun h => Finset.mem_image.mpr ⟨(t,s),h,rfl⟩

omit [DecidableEq V] in
theorem reverse {G H : Digraph V} (rev : ∀ s t, G.Adj s t → H.Adj t s) {s t : V}
    (p : Goes G s t) : Goes H t s := by
  obtain ⟨path⟩ := p
  induction path with
  | refl => exact ⟨.refl _⟩
  | cons arc _ back =>
    obtain ⟨w⟩ := back
    exact ⟨w.append (.cons (rev _ _ arc) (.refl _))⟩

theorem out_forest [Fintype V] (G : Digraph V) (B : Finset (V × V)) (r : V → V)
    (idem : ∀ s, r (r s) = r s)
    (constant : ∀ s t, (keep G B).Adj s t → r s = r t)
    (paths : ∀ s, Goes (keep G B) (r s) s) :
    ∃ C ⊆ B, C.card ≤ (Finset.univ.filter fun s => s ≠ r s).card ∧
      ∀ s, Goes (keep G C) (r s) s := by
  have same (s t : V) (edge : (keep (opposite G) (turn B)).Adj s t) : r s = r t :=
    (constant t s ⟨edge.1,(mem_turn B s t).mp edge.2⟩).symm
  have back (s : V) : Goes (keep (opposite G) (turn B)) s (r s) :=
    reverse (G:=keep G B) (H:=keep (opposite G) (turn B)) (fun x y h => ⟨h.1,(mem_turn B y x).mpr h.2⟩) (paths s)
  obtain ⟨C,sub,len,route⟩ := forest (opposite G) (turn B) r idem same back
  refine ⟨turn C,?_,Finset.card_image_le.trans len,?_⟩
  · rintro ⟨s,t⟩ h
    exact (mem_turn B t s).mp (sub ((mem_turn C s t).mp h))
  · intro s
    exact reverse (G:=keep (opposite G) C) (H:=keep G (turn C)) (fun x y h => ⟨h.1,(mem_turn C y x).mpr h.2⟩) (route s)

theorem two [Fintype V] (G : Digraph V) (B : Finset (V × V)) (r : V → V)
    (idem : ∀ s, r (r s) = r s)
    (constant : ∀ s t, (keep G B).Adj s t → r s = r t)
    (paths : ∀ s, Goes (keep G B) s (r s) ∧ Goes (keep G B) (r s) s) :
    ∃ C ⊆ B, C.card ≤ 2*(Finset.univ.filter fun s => s ≠ r s).card ∧ Covers G B C := by
  obtain ⟨L,sub,len,toward⟩ := forest G B r idem constant (fun s => (paths s).1)
  obtain ⟨R,sub',len',away⟩ := out_forest G B r idem constant (fun s => (paths s).2)
  refine ⟨L ∪ R,Finset.union_subset sub sub',?_,?_⟩
  · rw [two_mul]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add len len')
  · intro s t arc h
    obtain ⟨p⟩ := widen (C:=L ∪ R) Finset.subset_union_left (toward s)
    obtain ⟨q⟩ := widen (C:=L ∪ R) Finset.subset_union_right (away t)
    rw [constant s t ⟨arc,h⟩] at p
    exact ⟨p.append q⟩

end DirectedFlowCutGap.TwoProtectedForests
