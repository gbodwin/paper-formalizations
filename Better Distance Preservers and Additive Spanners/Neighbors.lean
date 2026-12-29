import Tracks
namespace Better.Greedy
open Finset
variable {V : Type*} [Fintype V] {G H : Arcs V} {E : ℕ}

def Heavy [DecidableEq V] (H : Arcs V) (S : Finset V) (k : ℕ) :=
  ∃ x, ∀ y ∈ S, (x,y) ∈ H ∧ 3*k ≤ (H.attach.filter (fun a => a.val.2 = y)).card

/-- Retain the common neighbor and all degree certificates from the
directed form of Lemma 9, needed to certify the choices of a round. -/
theorem high [DecidableEq V] (hG : Symm G) (le : H ⊆ G)
    (large : 4 * Fintype.card V * E < H.card) :
    ∃ S : Finset V, S.card = E ∧ Diameter G S 2 ∧ Heavy H S E ∧
      3*E^2 ≤ (H.attach.filter (fun a => a.val.2 ∈ S)).card := by
  let head := fun a : ↥H => a.val.2
  let tail := fun a : ↥H => a.val.1
  let deg := fun v => (H.attach.filter (fun a => head a = v)).card
  let big := fun a : ↥H => 3*E ≤ deg (head a)
  let T := H.attach.filter big
  have small : (H.attach.filter (fun a => ¬big a)).card ≤ Fintype.card V * (3*E) := by
    apply fiber_limit _ head
    intro v
    by_cases hv : deg v < 3*E
    · exact le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) hv.le
    · rw [filter_eq_empty_iff.mpr (by
        intro a ha eq
        apply (mem_filter.mp ha).2
        unfold big
        rw [eq]
        exact Nat.le_of_not_lt hv), card_empty]
      exact Nat.zero_le _
  have heavy : ∃ x, E ≤ (T.filter (fun a => tail a = x)).card := by
    by_contra! fail
    have h := fiber_limit T tail E (fun x => (fail x).le)
    have c := card_filter_add_card_filter_not (s := H.attach) big
    rw [card_attach] at c
    change T.card + _ = _ at c
    nlinarith
  obtain ⟨x,hx⟩ := heavy
  let U := T.filter (fun a => tail a = x)
  have eq : (U.image head).card = U.card := by
    apply card_image_of_injOn
    intro a ha b hb hh
    exact Subtype.ext (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hh)
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (s := U.image head) (n := E) (by rw [eq]; exact hx)
  have nb (y) (hy : y ∈ S) : (x,y) ∈ H ∧ 3*E ≤ deg y := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (sub hy)
    obtain ⟨ht,et⟩ := mem_filter.mp ha
    refine ⟨?_,(mem_filter.mp ht).2⟩
    rw [← et]
    exact a.property
  refine ⟨S,sz,?_,⟨x,nb⟩,?_⟩
  · intro y z hy hz
    exact ⟨2,le_rfl,⟨(Walk.one (hG (le (nb y hy).1))).join (Walk.one (le (nb z hz).1))⟩⟩
  · have h := sum_le_sum (s := S) (fun y hy => (nb y hy).2)
    rw [sum_const_nat (m := 3*E) (fun _ _ => rfl),sz] at h
    rw [← sum_card_fiberwise_eq_card_filter H.attach S head]
    exact le_trans (by ring_nf; exact le_rfl : 3*E^2 ≤ E*(3*E)) h
end Better.Greedy
