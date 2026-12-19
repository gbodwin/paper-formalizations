import OnlineReachabilityPreservers.RankWindowCounts

/-! A uniform upper bound for every packing of the two scores. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankWindows
open Finset
open scoped Classical
variable {s t : Finset Cell} {D h B q L S : ℕ}

private theorem divide (s : Finset Cell) (p : Cell → Prop) {a b : ℕ}
    (yes : ∀ t ⊆ s, (∀ x ∈ t, p x) → t.card ≤ a)
    (no : ∀ t ⊆ s, (∀ x ∈ t, ¬ p x) → t.card ≤ b) : s.card ≤ a+b := by
  rw [← card_filter_add_card_filter_not p]
  exact Nat.add_le_add (yes _ (filter_subset _ _) (fun _ e => (mem_filter.mp e).2))
    (no _ (filter_subset _ _) (fun _ e => (mem_filter.mp e).2))

theorem packing_bound (P : Packing s D h B q L) (width : D = h*S) (pos : 0 < S) :
    s.card ≤ (L+q)*B + (S*B + (q*B + (S*B + S*q))) := by
  apply divide s (fun a => count s D (block D a) ≤ L+q)
  · intro t sub small
    apply bins (block D) (fun a ha => P.fit a (sub ha))
    intro i
    by_cases on : (t.filter fun a => block D a = i).Nonempty
    · obtain ⟨a,ha⟩ := on
      obtain ⟨ta,eq⟩ := mem_filter.mp ha
      exact (card_le_card (filter_subset_filter _ sub)).trans (eq ▸ small a ta)
    · rw [not_nonempty_iff_eq_empty.mp on,card_empty]
      exact Nat.zero_le _
  intro u su many
  have big a ha : L+q < count s D (block D a) := Nat.lt_of_not_ge (many a ha)
  apply divide u (Mixed s D h)
  · intro t sub mixed
    apply bins (start D h) (fun a ha => lt_of_le_of_lt (Nat.sub_le _ _) (P.fit _ (su (sub ha))))
    intro j
    apply one_scale P width pos ((filter_subset _ _).trans (sub.trans su))
    intro a ha b hb
    obtain ⟨ta,ja⟩ := mem_filter.mp ha
    obtain ⟨tb,jb⟩ := mem_filter.mp hb
    exact same_slot P (su (sub ta)) (mixed a ta) (big a (sub ta)) (su (sub tb))
      (mixed b tb) (big b (sub tb)) (ja.trans jb.symm)
  intro v uv unmixed
  have sv := uv.trans su
  apply divide v (fun a => ¬ Repeat s D a)
  · exact fun _ sub => first_bound P (sub.trans sv)
  intro w vw rep
  have sw := vw.trans sv
  apply divide w (Old s D)
  · intro t sub old
    have st := sub.trans sw
    apply bins (block D) (fun a ha => P.fit a (st ha))
    intro j
    apply one_scale P width pos ((filter_subset _ _).trans st)
    intro a ha b hb
    obtain ⟨ta,ja⟩ := mem_filter.mp ha
    obtain ⟨tb,jb⟩ := mem_filter.mp hb
    have e := ja.trans jb.symm
    have same := old_pair P (st ta) (st tb) (not_not.mp (rep a (sub ta)))
      (not_not.mp (rep b (sub tb))) (old a ta) (old b tb) e
    exact ⟨e,gap_eq (st ta) (st tb) (unmixed a (vw (sub ta))) (unmixed b (vw (sub tb))) same e⟩
  intro t sub fresh
  have st := sub.trans sw
  apply bins Prod.snd (fun a ha => P.label a (st ha))
  intro j
  apply one_scale P width pos ((filter_subset _ _).trans st)
  intro a ha b hb
  obtain ⟨ta,ja⟩ := mem_filter.mp ha
  obtain ⟨tb,jb⟩ := mem_filter.mp hb
  have same := ja.trans jb.symm
  have e := fresh_pair (st ta) (st tb) (fresh a ta) (fresh b tb) same
  exact ⟨e,gap_eq (st ta) (st tb) (unmixed a (vw (sub ta))) (unmixed b (vw (sub tb))) same e⟩

end OnlineReachabilityPreservers.RankWindows
