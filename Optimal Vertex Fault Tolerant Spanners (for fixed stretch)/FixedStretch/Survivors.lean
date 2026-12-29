import FixedStretch.Meets

namespace FixedStretch
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def rev (S : Set (List V)) : Set (List V) := {l | l.reverse ∈ S}
def after (S : Set (List V)) : Set (List V) := {l | l.tail ∈ S}
def bad (S : Set (List V)) : Set (List V) := {l | ¬ Clear S l}

theorem chosen_rev (S : Set (List V)) (i : ℕ) :
    chosen G (rev S) i = chosen G S i := by
  apply Fintype.sum_equiv (Equiv.prodComm V V)
  intro x
  refine card_bij (fun p _ => p.reverse) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hl,hm⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_finsetWalkLength_iff.mpr
      (p.length_reverse.trans (mem_finsetWalkLength_iff.mp hl)),by change p.reverse.support ∈ S; rw [p.support_reverse]; exact hm⟩
  · intro p _ q _ h
    simpa using congrArg Walk.reverse h
  · intro q hq
    obtain ⟨hl,hm⟩ := mem_filter.mp hq
    refine ⟨q.reverse,mem_filter.mpr ⟨mem_finsetWalkLength_iff.mpr
      (q.length_reverse.trans (mem_finsetWalkLength_iff.mp hl)),?_⟩,q.reverse_reverse⟩
    change q.reverse.support.reverse ∈ S
    rw [q.support_reverse,List.reverse_reverse]
    exact hm

theorem chosen_union (S T : Set (List V)) (i : ℕ) :
    chosen G (S ∪ T) i ≤ chosen G S i + chosen G T i := by
  unfold chosen
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  simp only [Set.mem_union,filter_or]
  exact card_union_le _ _

theorem chosen_mono {S T : Set (List V)} (i : ℕ)
    (h : ∀ l ∈ S, l.length = i+1 → l ∈ T) : chosen G S i ≤ chosen G T i := by
  apply sum_le_sum
  intro x _
  apply card_le_card
  intro p hp
  obtain ⟨hl,hp⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hl,h _ hp (by rw [Walk.length_support,mem_finsetWalkLength_iff.mp hl])⟩

noncomputable def fiber (S : Set (List V)) (i : ℕ) (a b : V) :=
  ((G.finsetWalkLength i a b).filter fun p => p.support ∈ S).card

theorem fiber_succ (S : Set (List V)) (i : ℕ) (a b : V) :
    fiber G (after S) (i+1) a b = ∑ x ∈ G.neighborFinset a, fiber G S i x b := by
  let T (x : G.neighborSet a) := ((G.finsetWalkLength i x.val b).filter
    (fun p => p.support ∈ S)).image (fun p => Walk.cons x.property p)
  have he : ((G.finsetWalkLength (i+1) a b).filter fun p => p.support ∈ after S) =
      univ.biUnion T := by
    ext p
    constructor
    · intro hp
      cases p with
      | nil => simp [mem_finsetWalkLength_iff] at hp
      | @cons _ x _ h q =>
        refine mem_biUnion.mpr ⟨⟨x,h⟩,mem_univ _,mem_image.mpr ⟨q,?_,rfl⟩⟩
        simpa [mem_finsetWalkLength_iff,after] using (mem_filter.mp hp)
    · intro hp
      obtain ⟨x,_,hx⟩ := mem_biUnion.mp hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      obtain ⟨hl,hm⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_finsetWalkLength_iff.mpr
        ((Walk.length_cons _ q).trans (congrArg (·+1) (mem_finsetWalkLength_iff.mp hl))),hm⟩
  have hd : (↑(univ : Finset (G.neighborSet a)) : Set _).PairwiseDisjoint T := by
    intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨r,_,rfl⟩ := mem_image.mp hp
    obtain ⟨q,_,heq⟩ := mem_image.mp hq
    exact hxy (Subtype.ext ((Walk.cons.inj heq).1.symm))
  unfold fiber
  rw [he,card_biUnion hd]
  rw [sum_subtype (p := fun x => x ∈ G.neighborSet a) _
    (fun x => G.mem_neighborFinset a x)]
  apply sum_congr rfl
  intro x _
  exact card_image_of_injective _ (by intro p q hp; exact eq_of_heq (Walk.cons.inj hp).2)

theorem chosen_step (S : Set (List V)) (i : ℕ) :
    chosen G (after S) (i+1) = ∑ x : V × V, G.degree x.1 * fiber G S i x.1 x.2 := by
  change (∑ x : V × V, fiber G (after S) (i+1) x.1 x.2) = _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  simp_rw [fiber_succ]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp_rw [← Fintype.sum_extend_by_zero (G.neighborFinset _) (fun x => fiber G S i x b)]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [mem_neighborFinset,show ∀ a, G.Adj a x ↔ G.Adj x a from fun a => G.adj_comm a x,
    ← G.mem_neighborFinset x]
  rw [Fintype.sum_extend_by_zero,sum_const,card_neighborFinset_eq_degree,smul_eq_mul]

theorem chosen_upper (S : Set (List V)) (i M : ℕ) (hu : ∀ x, G.degree x ≤ M) :
    chosen G (after S) (i+1) ≤ M*chosen G S i := by
  rw [chosen_step]
  unfold chosen
  rw [mul_sum]
  exact sum_le_sum fun x _ => Nat.mul_le_mul_right _ (hu x.1)

theorem chosen_lower (S : Set (List V)) (i D : ℕ) (hl : ∀ x, D ≤ G.degree x) :
    D*chosen G S i ≤ chosen G (after S) (i+1) := by
  rw [chosen_step]
  unfold chosen
  rw [mul_sum]
  exact sum_le_sum fun x _ => Nat.mul_le_mul_right _ (hl x.1)

theorem all_walks (i : ℕ) : chosen G Set.univ i = total G ∅ i := by
  unfold total chosen routes
  apply sum_congr rfl
  intro x _
  congr 1
  ext p
  simp [Clear]

theorem total_zero : total G ∅ 0 = Fintype.card V := by
  rw [← all_walks]
  unfold chosen
  rw [Fintype.sum_prod_type]
  have h : ∀ x y : V, ((G.finsetWalkLength 0 x y).filter
      fun p => p.support ∈ (Set.univ : Set (List V))).card = if x = y then 1 else 0 := by
    intro x y
    by_cases h : x = y
    · subst y; simp [finsetWalkLength]
    · simp [finsetWalkLength,h]
  simp_rw [h]
  simp

theorem total_lower (i D : ℕ) (hl : ∀ x, D ≤ G.degree x) :
    Fintype.card V*D^i ≤ total G ∅ i := by
  induction i with
  | zero => simp [total_zero]
  | succ i ih =>
    have he := chosen_lower G Set.univ i D hl
    rw [show after (Set.univ : Set (List V)) = Set.univ by ext; simp [after],
      all_walks,all_walks] at he
    rw [pow_succ',← mul_assoc,mul_comm _ D,mul_assoc]
    exact (Nat.mul_le_mul_left D ih).trans he

theorem total_upper (i M : ℕ) (hu : ∀ x, G.degree x ≤ M) :
    total G ∅ i ≤ Fintype.card V*M^i := by
  induction i with
  | zero => simp [total_zero]
  | succ i ih =>
    have he := chosen_upper G Set.univ i M hu
    rw [show after (Set.univ : Set (List V)) = Set.univ by ext; simp [after],
      all_walks,all_walks] at he
    rw [pow_succ',← mul_assoc,mul_comm _ M,mul_assoc]
    exact he.trans (Nat.mul_le_mul_left M ih)

omit [Fintype V] [DecidableEq V] in
private theorem bad_inf {B : Set (List V)} {w l : List V} (hl : l ∈ B)
    (h : l <:+: w ∨ l.reverse <:+: w) : w ∈ bad B := by
  intro hw
  exact h.elim (hw l hl).1 (hw l hl).2

omit [Fintype V] [DecidableEq V] in
private theorem decomp {B : Set (List V)} {w : List V} (h : w ∈ bad B) :
    w ∈ (B ∪ rev B) ∪ (after (bad B) ∪ rev (after (bad B))) := by
  change ¬ Clear B w at h
  unfold Clear at h
  push Not at h
  obtain ⟨l,hl,hh⟩ := h
  have split : ∀ t : List V, (t = l ∨ t = l.reverse) → t <:+: w →
      w ∈ (B ∪ rev B) ∪ (after (bad B) ∪ rev (after (bad B))) := by
    rintro t ht ⟨a,b,rfl⟩
    cases a with
    | cons x xs =>
      right; left
      change xs ++ t ++ b ∈ bad B
      apply bad_inf hl
      rcases ht with rfl|rfl
      · exact Or.inl (List.infix_append ..)
      · exact Or.inr (List.infix_append ..)
    | nil =>
      simp only [List.nil_append]
      by_cases hb : b = []
      · subst b
        rcases ht with rfl|rfl
        · exact Or.inl (Or.inl (by simpa using hl))
        · left; right; simp [rev,hl]
      right; right
      change (t ++ b).reverse.tail ∈ bad B
      rw [List.reverse_append]
      have hn : b.reverse ≠ [] := by simpa using hb
      cases he : b.reverse with
      | nil => contradiction
      | cons x xs =>
        apply bad_inf hl
        rcases ht with rfl|rfl
        · exact Or.inr List.infix_append_right
        · left
          simp only [List.reverse_reverse,List.cons_append,List.tail_cons]
          exact List.infix_append_right
  by_cases hc : l <:+: w
  · exact split _ (.inl rfl) hc
  · exact split _ (.inr rfl) (hh hc)

theorem bad_step (B : Set (List V)) (i M : ℕ) (hu : ∀ x, G.degree x ≤ M) :
    chosen G (bad B) (i+1) ≤ 2*chosen G B (i+1) + 2*M*chosen G (bad B) i := by
  apply (chosen_mono G _ (fun _ hw _ => decomp (B := B) hw)).trans
  apply (chosen_union G _ _ _).trans
  have h1 := chosen_union G B (rev B) (i+1)
  have h2 := chosen_union G (after (bad B)) (rev (after (bad B))) (i+1)
  rw [chosen_rev] at h1 h2
  have h3 := chosen_upper G (bad B) i M hu
  nlinarith

theorem bad_zero (B : Set (List V)) (hb : [] ∉ B) :
    chosen G (bad B) 0 ≤ 2*chosen G B 0 := by
  have hh : [] ∉ bad B := by
    intro h
    apply h
    intro l hl
    have hn : l ≠ [] := fun e => hb (e ▸ hl)
    simp [hn]
  have hs : ∀ l ∈ bad B, l.length = 0+1 → l ∈ B ∪ rev B := by
    intro l hl he
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp he
    rcases decomp hl with h | (h|h)
    · exact h
    · exact (hh h).elim
    · exact (hh (by simpa [rev,after] using h)).elim
  apply (chosen_mono G _ hs).trans
  have h := chosen_union G B (rev B) 0
  rw [chosen_rev,← two_mul] at h
  exact h

theorem partition_walks (B : Set (List V)) (i : ℕ) :
    total G B i + chosen G (bad B) i = total G ∅ i := by
  rw [← all_walks]
  unfold chosen total routes
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  conv_rhs => simp
  rw [← card_union_of_disjoint (by
    apply Finset.disjoint_left.mpr
    intro a ha h
    exact (show ¬ Clear B a.support from (mem_filter.mp h).2) (mem_filter.mp ha).2)]
  congr 1
  ext p
  simp only [mem_union,mem_filter]
  change (_ ∧ Clear B p.support ∨ _ ∧ ¬ Clear B p.support) ↔ _
  tauto

theorem bad_bound (B : Set (List V)) (k M Q : ℕ) (hu : ∀ x, G.degree x ≤ M)
    (hb : [] ∉ B) (hc : ∀ i ≤ k, Q*chosen G B i ≤ total G ∅ i)
    (i : ℕ) (hi : i ≤ k) :
    Q*chosen G (bad B) i ≤ 2*4^i*(Fintype.card V*M^i) := by
  induction i with
  | zero =>
    apply (Nat.mul_le_mul_left Q (bad_zero G B hb)).trans
    have hh := (hc 0 hi).trans (total_upper G 0 M hu)
    nlinarith
  | succ i ih =>
    have ih' := ih (by omega)
    apply (Nat.mul_le_mul_left Q (bad_step G B i M hu)).trans
    have hh := (hc (i+1) hi).trans (total_upper G _ M hu)
    have h4 : 1 ≤ 4^i := by exact Nat.one_le_pow i 4 (by omega)
    have hx := Nat.mul_le_mul_right (Fintype.card V*M^(i+1)) h4
    have hp := Nat.mul_le_mul_left (2*M) ih'
    rw [pow_succ,pow_succ]
    rw [pow_succ] at hh hx
    nlinarith

/-- Lemma 6 with reciprocal fraction Q ≥ 4(4R)^k, where all degrees
lie between D and R*D. Lists in B represent walks and are nonempty. -/
theorem lemma6 (B : Set (List V)) (k D R Q : ℕ) (hR : 1 ≤ R)
    (hl : ∀ x, D ≤ G.degree x) (hu : ∀ x, G.degree x ≤ R*D)
    (hb : [] ∉ B) (hQ : 4*(4*R)^k ≤ Q)
    (hc : ∀ i ≤ k, Q*chosen G B i ≤ total G ∅ i)
    (i : ℕ) (hi : i ≤ k) :
    Fintype.card V * D^i ≤ 2 * total G B i ∧
    total G B i ≤ Fintype.card V * (R*D)^i := by
  have h1 := bad_bound G B k _ Q hu hb hc i hi
  have h2 : 4*(4*R)^i ≤ Q :=
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by positivity) hi)).trans hQ
  have h3 : 2*chosen G (bad B) i ≤ Fintype.card V * D^i := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Q by exact lt_of_lt_of_le (by positivity) hQ)
    calc
      _ = 2*(Q*chosen G (bad B) i) := by ring
      _ ≤ 2*(2*4^i*(Fintype.card V*(R*D)^i)) := Nat.mul_le_mul_left 2 h1
      _ = 4*(4*R)^i*(Fintype.card V * D^i) := by simp only [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ h2
  have h4 := total_lower G i D hl
  have h5 := total_upper G i _ hu
  have h6 := partition_walks G B i
  omega

end FixedStretch
