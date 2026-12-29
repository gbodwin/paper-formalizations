import VFTEmulators.Lightest

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section

variable {V : Type*} [DecidableEq V] {f q : ℕ}

def users (S : Finset V) (A : V → Finset V) (z : V) :=
  S.filter fun a => z ∈ A a

structure Packing (U : Finset V) (C : V → Finset V) (w : V → ℝ≥0∞)
    (q f : ℕ) (S : Finset V) (A : V → Finset V) : Prop where
  sub : S ⊆ U
  size : S.card ≤ q
  leaves : ∀ a ∈ S, A a ⊆ C a ∧ (A a).card = q
  load : ∀ z, (users S A z).card ≤ f+1
  cover : ∀ y ∈ U, y ∉ S → q+f ≤ (C y).card →
    (S.card = q ∧ ∀ a ∈ S, w a ≤ w y) ∨
      (∀ F : Finset V, F.card ≤ f →
        ∃ a ∈ S, a ∉ F ∧ w a ≤ w y ∧ ∃ z ∈ C a, z ∈ C y ∧ z ∉ F)

theorem users_update (S : Finset V) (A : V → Finset V) (y : V) (T : Finset V)
    (hy : y ∉ S) (z : V) :
    users (insert y S) (Function.update A y T) z =
      if z ∈ T then insert y (users S A z) else users S A z := by
  ext a
  by_cases ha : a = y
  · subst a
    split <;> simp_all [users]
  split <;> simp [users,ha,Function.update_of_ne]

/-- Process candidates in increasing weight. Admit a center only when it can
assign q distinct leaves, each with at most f previous assignments. -/
theorem pack_exists (U : Finset V) (C : V → Finset V) (w : V → ℝ≥0∞) (q f : ℕ) :
    ∃ S A, Packing U C w q f S A := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases empty : U.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp empty]
      exact ⟨∅,fun _ => ∅,Subset.rfl,by simp,by simp,by simp [users],by simp⟩
    obtain ⟨y,hy,high⟩ := U.exists_max_image w empty
    obtain ⟨S,A,p⟩ := ih (U.erase y) (erase_ssubset hy)
    have sub := p.sub.trans (erase_subset ..)
    have ny : y ∉ S := fun h => (mem_erase.mp (p.sub h)).1 rfl
    have inherited : ∀ x ∈ U, x ≠ y → x ∉ S → q+f ≤ (C x).card →
        (S.card = q ∧ ∀ a ∈ S, w a ≤ w x) ∨
        (∀ F : Finset V, F.card ≤ f →
          ∃ a ∈ S, a ∉ F ∧ w a ≤ w x ∧ ∃ z ∈ C a, z ∈ C x ∧ z ∉ F) :=
      fun x hx ne => p.cover x (mem_erase.mpr ⟨ne,hx⟩)
    by_cases full : S.card = q
    · refine ⟨S,A,sub,p.size,p.leaves,p.load,?_⟩
      intro x hx nx cx
      by_cases h : x = y
      · subst x
        exact .inl ⟨full,fun a ha => high _ (sub ha)⟩
      exact inherited x hx h nx cx
    let free := (C y).filter fun z => (users S A z).card ≤ f
    by_cases enough : q ≤ free.card
    · obtain ⟨T,t,hq⟩ := exists_subset_card_eq enough
      have lt : S.card < q := lt_of_le_of_ne p.size full
      refine ⟨insert y S,Function.update A y T,insert_subset hy sub,?_,?_,?_,?_⟩
      · rw [card_insert_of_notMem ny]
        exact lt
      · intro a ha
        rcases mem_insert.mp ha with rfl | h
        · rw [Function.update_self]
          exact ⟨t.trans (filter_subset ..),hq⟩
        rw [Function.update_of_ne (mem_erase.mp (p.sub h)).1]
        exact p.leaves a h
      · intro z
        rw [users_update S A y T ny]
        split
        · rename_i hz
          exact (card_insert_le ..).trans (Nat.add_le_add_right (mem_filter.mp (t hz)).2 1)
        exact p.load _
      · intro x hx nx cx
        have ne : x ≠ y := fun h => nx (mem_insert.mpr (.inl h))
        have ns : x ∉ S := fun h => nx (mem_insert.mpr (.inr h))
        have old := (inherited x hx ne ns cx).resolve_left (fun h => full h.1)
        right
        intro F hF
        obtain ⟨a,ha,h⟩ := old F hF
        exact ⟨a,mem_insert_of_mem ha,h⟩
    · refine ⟨S,A,sub,p.size,p.leaves,p.load,?_⟩
      intro x hx nx cx
      by_cases h : x = y
      case neg => exact inherited x hx h nx cx
      subst x
      right
      intro F hF
      have large : (free ∪ F).card < (C y).card :=
        lt_of_le_of_lt (card_union_le ..) (by omega)
      obtain ⟨z,hz,hfree⟩ := exists_mem_notMem_of_card_lt_card large
      have zf : z ∉ F := fun a => hfree (mem_union_right _ a)
      have used : f < (users S A z).card :=
        lt_of_not_ge fun h => hfree (mem_union_left _ (mem_filter.mpr ⟨hz,h⟩))
      obtain ⟨a,ha,haf⟩ := exists_mem_notMem_of_card_lt_card (hF.trans_lt used)
      obtain ⟨aS,za⟩ := mem_filter.mp ha
      exact ⟨a,aS,haf,high _ (sub aS),z,(p.leaves _ aS).1 za,hz,zf⟩

def reach2 (S : Finset V) (A : V → Finset V) (F : Finset V) :=
  (S \ F).biUnion fun a => A a \ F

theorem reach2_size {U S F : Finset V} {C A : V → Finset V} {w : V → ℝ≥0∞} {s : ℕ}
    (p : Packing U C w (s+f) f S A) (full : S.card = s+f) (hf : F.card ≤ f) :
    s*s ≤ (reach2 S A F).card * (f+1) := by
  let R := reach2 S A F
  have many : s ≤ (S \ F).card := le_trans (by omega) (le_card_sdiff F S)
  have per : ∀ a ∈ S \ F, s ≤ (A a \ F).card := by
    intro a ha
    have eq := (p.leaves _ (mem_sdiff.mp ha).1).2
    exact le_trans (by omega) (le_card_sdiff F (A a))
  have tot := sum_le_sum per
  rw [sum_const,Nat.nsmul_eq_mul] at tot
  calc
    _ ≤ (S \ F).card*s := Nat.mul_le_mul_right _ many
    _ ≤ ∑ a ∈ S \ F, (A a \ F).card := tot
    _ = ∑ a ∈ S \ F, ∑ z ∈ R, if z ∈ A a \ F then 1 else 0 := by
      apply sum_congr rfl
      intro a ha
      rw [← sum_filter,← card_eq_sum_ones]
      congr 1
      ext z
      exact ⟨fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,ha,h⟩,h⟩,fun h => (mem_filter.mp h).2⟩
    _ = ∑ z ∈ R, ∑ a ∈ S \ F, if z ∈ A a \ F then 1 else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_card_nsmul
      intro z _
      rw [← sum_filter,← card_eq_sum_ones]
      apply le_trans _ (p.load z)
      apply card_le_card
      intro a ha
      obtain ⟨h1,h2⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_sdiff.mp h1).1,(mem_sdiff.mp h2).1⟩

end
end VFTEmulators
