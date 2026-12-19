import OnlineReachabilityPreservers.RankWindows

/-! Count positions by their block, their piece, or the earlier block
selected by a large gap. Each of the last three classes has at most S
positions per key when the block width is h*S. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankWindows
open Finset
open scoped Classical
variable {s t : Finset Cell} {D h B q L S : ℕ} {a b : Cell}

def Old (s : Finset Cell) (D : ℕ) (a : Cell) :=
  ∃ x ∈ s, a.2 = x.2 ∧ block D x < block D a

def Repeat (s : Finset Cell) (D : ℕ) (a : Cell) :=
  ∃ x ∈ s, a.2 = x.2 ∧ block D x = block D a ∧ x.1 < a.1

theorem last_label (P : Packing s D h B q L) (ha : a ∈ s) (hb : b ∈ s)
    (ra : Repeat s D a) (ob : Old s D b)
    (e : block D a = block D b) (lt : a.1 < b.1) : a.2 = b.2 := by
  by_contra diff
  obtain ⟨x,sx,ax,bx,xa⟩ := ra
  obtain ⟨y,sy,by',yb⟩ := ob
  have yx : y.1 < x.1 := Nat.lt_of_div_lt_div (show block D y < block D x by omega)
  exact P.near y sy b hb x sx a ha by'.symm ax.symm (by omega) yx.le xa lt

theorem old_pair (P : Packing s D h B q L) (ha : a ∈ s) (hb : b ∈ s)
    (ra : Repeat s D a) (rb : Repeat s D b) (oa : Old s D a) (ob : Old s D b)
    (e : block D a = block D b) : a.2 = b.2 := by
  rcases lt_trichotomy a.1 b.1 with lt|eq|lt
  · exact last_label P ha hb ra ob e lt
  · rw [P.unique a ha b hb eq]
  · exact (last_label P hb ha rb oa e.symm lt).symm

theorem fresh_pair (ha : a ∈ s) (hb : b ∈ s)
    (oa : ¬ Old s D a) (ob : ¬ Old s D b) (e : a.2 = b.2) :
    block D a = block D b := by
  exact le_antisymm (le_of_not_gt fun l => oa ⟨b,hb,e,l⟩)
    (le_of_not_gt fun l => ob ⟨a,ha,e.symm,l⟩)

theorem gap_eq (ha : a ∈ s) (hb : b ∈ s)
    (na : ¬ Mixed s D h a) (nb : ¬ Mixed s D h b)
    (e : a.2 = b.2) (f : block D a = block D b) : gap h a = gap h b :=
  le_antisymm (le_of_not_gt fun l => na ⟨b,hb,e,f,l⟩)
    (le_of_not_gt fun l => nb ⟨a,ha,e.symm,f.symm,l⟩)

theorem one_scale (P : Packing s D h B q L) (width : D = h*S) (pos : 0 < S)
    (sub : t ⊆ s) (same : ∀ a ∈ t, ∀ b ∈ t, block D a = block D b ∧ gap h a = gap h b) :
    t.card ≤ S := by
  rw [← card_range S]
  apply card_le_card_of_injOn (fun x => (x.1/h)%S)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ pos)
  intro a ha b hb eq
  obtain ⟨ab,g⟩ := same a ha b hb
  have rem : a.1 % h = b.1 % h := by
    unfold gap at g
    have := (Nat.pow_right_injective (by decide : 1 < (4:ℕ))) g
    omega
  have d : a.1 / h / S = b.1 / h / S := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← width]
    exact ab
  change a.1 / h % S = b.1 / h % S at eq
  have quotient := Nat.mod_add_div (a.1/h) S
  rw [eq,d,Nat.mod_add_div] at quotient
  apply P.unique _ (sub ha) _ (sub hb)
  have posEq := Nat.mod_add_div a.1 h
  rw [rem,← quotient,Nat.mod_add_div] at posEq
  exact posEq.symm

theorem bins {n r : ℕ} (f : Cell → ℕ) (fit : ∀ a ∈ t, f a < n)
    (small : ∀ b, (t.filter fun a => f a = b).card ≤ r) : t.card ≤ r*n := by
  simpa using card_le_mul_card_image_of_maps_to (f:=f) (s:=t) (t:=range n)
    (fun a ha => mem_range.mpr (fit a ha)) r (fun b _ => small b)

theorem first_bound (P : Packing s D h B q L)
    (sub : t ⊆ s) (one : ∀ a ∈ t, ¬ Repeat s D a) : t.card ≤ q*B := by
  apply bins (block D) (fun a ha => P.fit _ (sub ha))
  intro j
  rw [← card_range q]
  apply card_le_card_of_injOn Prod.snd
  · exact fun a h => mem_range.mpr (P.label a (sub (mem_filter.mp h).1))
  intro a ha b hb eq
  obtain ⟨ta,ja⟩ := mem_filter.mp ha
  obtain ⟨tb,jb⟩ := mem_filter.mp hb
  rcases lt_trichotomy a.1 b.1 with l|e|l
  · exact (one b tb ⟨a,sub ta,eq.symm,ja.trans jb.symm,l⟩).elim
  · exact P.unique _ (sub ta) _ (sub tb) e
  exact (one a ta ⟨b,sub tb,eq,jb.trans ja.symm,l⟩).elim

end OnlineReachabilityPreservers.RankWindows
