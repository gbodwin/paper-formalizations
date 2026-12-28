import RestorableShortestPaths.PaddedFlood
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Locally recognized covered balls

Once its neighbors broadcast their center IDs, a vertex can test membership
of an entire one-hop-larger ball with one Boolean broadcast per neighbor.
Center labels are stored locally. No graph-distance matrix is an input.
-/

namespace RestorableShortestPaths.Schedule.Padding.Local

open Flood
variable {n L D d : Nat} {G : Graph (Fin n)} {N : Ports n}

def test (N : Ports n) (root : Fin n → Fin n) : Nat → Fin n → Bool
  | 0,_ => true
  | r+1,v => test N root r v &&
      decide ((N v).filter (fun u => ¬ (root u = root v ∧ test N root r u = true)) = ∅)

@[simp] theorem test_next (root : Fin n → Fin n) (r : Nat) (v : Fin n) :
    test N root (r+1) v = true ↔ test N root r v = true ∧
      ∀ u ∈ N v, root u = root v ∧ test N root r u = true := by
  simp [test, Finset.filter_eq_empty_iff]

def Ball (G : Graph (Fin n)) (root : Fin n → Fin n) (v : Fin n) (r : Nat) :=
  ∀ u p, Walk G v u p → p.length ≤ r → root u = root v

theorem test_iff (hN : ∀ v u, u ∈ N v ↔ G.adj v u) (root : Fin n → Fin n) (r : Nat) (v : Fin n) :
    test N root r v = true ↔ Ball G root v r := by
  induction r generalizing v with
  | zero =>
    refine ⟨fun _ u p hw hl => ?_,fun _ => rfl⟩
    have he : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst p
    exact congrArg root hw.nil_eq.symm
  | succ r ih =>
    rw [test_next]
    constructor
    · rintro ⟨_,hs⟩ u p hw hl
      cases hw with
      | nil => rfl
      | cons ha hp =>
        obtain ⟨he,hh⟩ := hs _ ((hN ..).mpr ha)
        exact ((ih _).mp hh _ _ hp (by simpa using hl)).trans he
    · intro hb
      refine ⟨(ih _).mpr (fun u p hp hl => hb u p hp (by omega)),fun u hu => ?_⟩
      have ha := (hN v u).mp hu
      have he : root u = root v := hb u _ (Walk.single ha) (by simp)
      refine ⟨he,(ih _).mpr (fun w p hp hl => ?_)⟩
      exact (hb w _ (Walk.cons ha hp) (by simpa using hl)).trans he.symm

def copies (N : Ports n) (root : Fin L → Fin n → Fin n) (v : Fin n) (r : Nat) :=
  (Finset.univ.filter (fun i => test N (root i) r v = true)).image
    (fun i => finProdFinEquiv (i,root i v))

theorem card_copies (root : Fin L → Fin n → Fin n) (v : Fin n) (r : Nat) :
    (copies N root v r).card = (Finset.univ.filter fun i => test N (root i) r v = true).card := by
  unfold copies
  apply Finset.card_image_of_injective
  exact fun i j he => congrArg Prod.fst (finProdFinEquiv.injective he)

theorem nested (root : Fin L → Fin n → Fin n) {u v : Fin n} (r : Nat) (he : u=v ∨ u∈N v) :
    copies N root v (r+1) ⊆ copies N root u r := by
  intro c hc
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
  have ht := (test_next _ _ _).mp (Finset.mem_filter.mp hi).2
  rcases he with rfl | hu
  · exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht.1⟩,rfl⟩
  · obtain ⟨hid,hh⟩ := ht.2 _ hu
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,by rw [hid]⟩

theorem coverage (hN : ∀ v u, u ∈ N v ↔ G.adj v u) (root : Fin L → Fin n → Fin n)
    (h : ∀ v, ∃ S : Finset (Fin L), 2*D ≤ S.card ∧ ∀ i ∈ S, Ball G (root i) v d)
    (v : Fin n) (r : Nat) (hr : r ≤ d) :
    2*D ≤ (copies N root v r).card ∧ (copies N root v r).card ≤ L := by
  obtain ⟨S,hs,hball⟩ := h v
  rw [card_copies]
  refine ⟨hs.trans (Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)),?_⟩
  · exact (test_iff hN _ _ _).mpr fun u p hp hl => hball i hi _ _ hp (hl.trans hr)
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)

end RestorableShortestPaths.Schedule.Padding.Local
