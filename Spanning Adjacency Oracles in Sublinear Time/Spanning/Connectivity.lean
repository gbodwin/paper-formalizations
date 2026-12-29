import Spanning.Cuts

/-! Definition 1.2, printed p. 2. Use edge connectivity defined by
survival after arbitrary edge deletions. Deletions outside G have no effect. -/
namespace Spanning
open Finset
variable {V : Type} [DecidableEq V] {G H : Graph V} {k r : ℕ} {x y : V}

def Robust (G : Graph V) (x y : V) (r : ℕ) :=
  ∀ F : Graph V, F.card < r → Reach (G \ F) x y

theorem certificate_pairs (h : Certificate G H k) (a : Robust G x y r) :
    Robust H x y (min k r) := by
  intro F lt
  have s := h.2 (F ∩ G) inter_subset_right
    ((card_le_card inter_subset_left).trans_lt (lt_min_iff.mp lt).1)
  have g : Reach (G \ (F ∩ G)) x y :=
    (a F (lt_min_iff.mp lt).2).mono (fun _ e =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,fun i => (mem_sdiff.mp e).2 (mem_inter.mp i).1⟩)
  apply ((s.2 _ _).mp g).mono
  intro e he
  obtain ⟨eh,hi⟩ := mem_sdiff.mp he
  exact mem_sdiff.mpr ⟨eh,fun ef => hi (mem_inter.mpr ⟨ef,h.1 eh⟩)⟩

theorem extra_edge (sub : H ⊆ G) {e : V × V} (hg : e ∈ G) (hh : e ∉ H)
    (a : Robust H e.1 e.2 r) : Robust G e.1 e.2 (r+1) := by
  intro F lt
  by_cases ef : e ∈ F
  · have l : (F.erase e).card < r := by
      have := card_erase_lt_of_mem ef
      omega
    apply (a _ l).mono
    intro f hf
    obtain ⟨fh,miss⟩ := mem_sdiff.mp hf
    have ne : f ≠ e := fun eq => hh (eq ▸ fh)
    exact mem_sdiff.mpr ⟨sub fh,fun ff => miss (mem_erase.mpr ⟨ne,ff⟩)⟩
  · exact Reach.edge (mem_sdiff.mpr ⟨hg,ef⟩)

theorem of_pairs (sub : H ⊆ G)
    (p : ∀ u v i, Robust G u v i → Robust H u v (min k i)) : Certificate G H k := by
  refine ⟨sub,fun F _ lt => spans_of_edges (fun _ h =>
    mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩) ?_⟩
  intro e he
  obtain ⟨eg,nf⟩ := mem_sdiff.mp he
  by_cases eh : e ∈ H
  · exact Reach.edge (mem_sdiff.mpr ⟨eh,nf⟩)
  have aux : ∀ i ≤ k, Robust H e.1 e.2 i := by
    intro i
    induction i with
    | zero => exact fun _ _ h => False.elim (Nat.not_lt_zero _ h)
    | succ i ih =>
      intro le
      have g := extra_edge sub eg eh (ih (by omega))
      exact min_eq_right le ▸ p _ _ _ g
  exact aux k le_rfl F lt

theorem pair_characterization :
    Certificate G H k ↔ H ⊆ G ∧ ∀ u v i, Robust G u v i → Robust H u v (min k i) :=
  ⟨fun h => ⟨h.1,fun _ _ _ => certificate_pairs h⟩,fun h => of_pairs h.1 h.2⟩

end Spanning
