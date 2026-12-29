import EpicFail.Extension
noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] {H : Edges V} {B : Blocks V}
  {x y z u v : V} {l t : List V} {i j k m n D : ℕ}

omit [DecidableEq V] in
theorem peel_last (pos : 0 < l.length) (eq : l.getLastD u = z) :
    ∃ a, l = a ++ [z] := by
  induction l generalizing u with
  | nil => simp at pos
  | cons a l ih =>
    rw [List.getLastD_cons] at eq
    by_cases h : l = []
    · subst l; exact ⟨[],by simp [← eq]⟩
    obtain ⟨b,rfl⟩ := ih (List.length_pos_iff.mpr h) eq
    exact ⟨a::b,rfl⟩

omit [DecidableEq V] in
theorem peel_shared (hn : (u::l).Nodup) (eq : l.getLastD u = z)
    (he : s(z,x) ∈ edges u l) : ∃ a, l = a ++ [z] ∧ a.getLastD u = x := by
  have pos : 0 < l.length := by
    rw [← edges_length u]; exact List.length_pos_of_mem he
  obtain ⟨a,rfl⟩ := peel_last pos eq
  rw [edges_append,edges,edges,List.mem_append,List.mem_singleton] at he
  rw [← List.cons_append,List.nodup_append] at hn
  have no : z ∉ u::a := fun h => hn.2.2 z h z (by simp) rfl
  have same := he.resolve_left (fun h => no (vertex_of_edge h (by simp)))
  rcases Sym2.eq_iff.mp same with ⟨h,_⟩|⟨_,h⟩
  · exact (no (h.symm ▸ last_mem u a)).elim
  · exact ⟨a,rfl,h.symm⟩

theorem chain_cut (ch : chain B u (l ++ t)) : chain B u l := by
  induction l generalizing u with
  | nil => trivial
  | cons v l ih =>
    rw [List.cons_append,chain] at ch
    exact ⟨fun z hz => ch.1 _ (List.mem_append_left _ hz),ih ch.2⟩

def Within (H : Edges V) (u : V) (l : List V) := ∀ a ∈ edges u l, a ∈ H

omit [DecidableEq V] in
theorem Within.peel (h : Within H u (l ++ [z])) :
    Within H u l ∧ s(l.getLastD u,z) ∈ H := by
  unfold Within at *
  rw [edges_append] at h
  exact ⟨fun a ha => h _ (List.mem_append_left _ ha),h _ (List.mem_append_right _
    (List.mem_cons_self ..))⟩

variable [Fintype V]
theorem deg (bound : ∀ u, (incident H u).card ≤ D) (u : V) : (nbr H u).card ≤ D := by
  refine (Finset.card_le_card_of_injOn (fun v => s(u,v)) ?_ ?_).trans (bound u)
  · exact fun _ hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2,by simp⟩
  · intro a _ b _ eq
    rcases Sym2.eq_iff.mp eq with h|h
    · exact h.2
    · exact h.2.trans h.1

theorem walks (bound : ∀ u, (incident H u).card ≤ D) (u : V) (i : ℕ) :
    ∃ S : Finset (List V), S.card ≤ D^i ∧ ∀ l, l.length = i → Within H u l → l ∈ S := by
  induction i generalizing u with
  | zero =>
    exact ⟨{[]},by simp,fun l hl _ => by simp [List.eq_nil_of_length_eq_zero hl]⟩
  | succ i ih =>
    choose T cap mem using ih
    refine ⟨(nbr H u).biUnion fun v => (T v).image (List.cons v),?_,?_⟩
    · rw [pow_succ']
      exact (Finset.card_biUnion_le_card_mul _ _ _ (fun v _ =>
        Finset.card_image_le.trans (cap v))).trans (Nat.mul_le_mul_right _ (deg bound u))
    intro l hl p
    cases l with
    | nil => simp at hl
    | cons v l =>
      refine Finset.mem_biUnion.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        p _ (List.mem_cons_self ..)⟩,Finset.mem_image.mpr ⟨l,mem v l (by simpa using hl) ?_,rfl⟩⟩
      exact fun a ha => p a (List.mem_cons_of_mem _ ha)

end EpicFail.Odd
