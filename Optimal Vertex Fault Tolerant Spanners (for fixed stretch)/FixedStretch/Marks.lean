import FixedStretch.Survivors

namespace FixedStretch
open SimpleGraph Finset VFTSpanners
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem unpack {a b : V} {i : ℕ} (S : Set (List V)) {p : G.Walk a b}
    (hp : p ∈ (G.finsetWalkLength i a b).filter (fun p => p.support ∈ S)) :
    p.length = i ∧ p.support ∈ S :=
  ⟨mem_finsetWalkLength_iff.mp (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

theorem chosen_eq (S : Set (List V)) (i : ℕ) :
    chosen G S i = ∑ x : V × V, fiber G S i x.1 x.2 := rfl

theorem chosen_sum {A : Type*} (U : Finset A) (S : A → Set (List V)) (i : ℕ) :
    chosen G {l | ∃ x ∈ U, l ∈ S x} i ≤ ∑ x ∈ U, chosen G (S x) i := by
  classical
  unfold chosen
  rw [sum_comm (s := U)]
  refine sum_le_sum ?_
  intro x _
  apply le_trans _ card_biUnion_le
  apply card_le_card
  intro p hp
  obtain ⟨hl,y,hy,hm⟩ := unpack G {l | ∃ x ∈ U, l ∈ S x} hp
  exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_finsetWalkLength_iff.mpr hl,hm⟩⟩

theorem fiber_cap (M : ℕ) (hu : ∀ x, G.degree x ≤ M) (i : ℕ) (a b : V) :
    fiber G Set.univ (i+1) a b ≤ M^i := by
  induction i generalizing a with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro p hp q hq
    exact Walk.eq_of_length_le_one (unpack G Set.univ hp).1.le
      (unpack G Set.univ hq).1.le
  | succ i ih =>
    have ht : after (Set.univ : Set (List V)) = Set.univ := by ext; simp [after]
    rw [← ht, fiber_succ,pow_succ']
    exact (sum_le_card_nsmul _ _ _ (fun x _ => ih x)).trans (by
      rw [smul_eq_mul,card_neighborFinset_eq_degree]; exact Nat.mul_le_mul_right _ (hu a))

def mark (x u v : V) : Set (List V) := {w | ∃ l, w = x :: (l ++ [u,v])}

theorem mark_bound (M : ℕ) (hu : ∀ x, G.degree x ≤ M) (i : ℕ) (x u v : V) :
    chosen G (mark x u v) (i+2) ≤ M^i := by
  rw [← chosen_rev,chosen_eq,Fintype.sum_eq_single (v,x)]
  · let T := (G.finsetWalkLength (i+1) u x)
    let L := (G.finsetWalkLength (i+2) v x).filter fun p => p.support ∈ rev (mark x u v)
    have hs : L.image Walk.support ⊆ T.image (fun q => v :: q.support) := by
      intro l hl
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
      obtain ⟨hl,t,ht⟩ := mem_filter.mp hp
      have he := congrArg List.reverse ht
      simp only [List.reverse_reverse,List.reverse_cons,List.reverse_append,List.reverse_nil,
        List.nil_append,List.cons_append] at he
      cases p with
      | nil => simp [mem_finsetWalkLength_iff] at hl
      | @cons _ y _ h q =>
        have hy : y = u := by
          have hq : q.support = u :: (t.reverse ++ [x]) := (List.cons.inj he).2
          rw [← q.head_support]; simp [hq]
        subst y
        refine mem_image.mpr ⟨q,mem_finsetWalkLength_iff.mpr ?_,rfl⟩
        simpa using mem_finsetWalkLength_iff.mp hl
    have hb : T.card ≤ M^i := by simpa [T,fiber] using fiber_cap G M hu i u x
    change L.card ≤ _
    rw [← card_image_of_injective L Walk.support_injective]
    exact (card_le_card hs).trans (card_image_le.trans hb)
  · rintro ⟨a,b⟩ hn
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨_,t,ht⟩ := mem_filter.mp hp
    apply hn
    have he := congrArg List.reverse ht
    simp only [List.reverse_reverse,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.nil_append,List.cons_append] at he
    apply Prod.ext
    · rw [← p.head_support]; simp [he]
    · rw [← p.getLast_support]; simp [he]

def stamps (z : V × Sym2 V) : Set (List V) :=
  {l | ∃ u v, z.2 = s(u,v) ∧ l ∈ mark z.1 u v}

theorem stamp_bound (M : ℕ) (hu : ∀ x, G.degree x ≤ M) (i : ℕ) (z : V × Sym2 V) :
    chosen G (stamps z) (i+2) ≤ 2*M^i := by
  rcases z with ⟨x,e⟩
  induction e with | _ a b =>
    have hs : stamps (x,s(a,b)) ⊆ mark x a b ∪ mark x b a := by
      rintro l ⟨u,v,he,hl⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl hl
      · exact Or.inr hl
    apply (chosen_mono G _ (fun _ h _ => hs h)).trans
    rw [two_mul]
    exact (chosen_union G _ _ _).trans
      (Nat.add_le_add (mark_bound G M hu i x a b) (mark_bound G M hu i x b a))

def marks (B : Finset (V × Sym2 V)) := {l | ∃ z ∈ B, l ∈ stamps z}

theorem marks_bound (M : ℕ) (hu : ∀ x, G.degree x ≤ M) (i : ℕ)
    (B : Finset (V × Sym2 V)) :
    chosen G (marks B) (i+2) ≤ B.card*(2*M^i) := by
  exact (chosen_sum G B stamps _).trans
    (sum_le_card_nsmul _ _ _ (fun x _ => stamp_bound G M hu i x))

theorem bad_short (S : Set (List V)) (i : ℕ)
    (h : ∀ l ∈ S, i + 1 < l.length) : chosen G (bad S) i = 0 := by
  unfold chosen
  apply sum_eq_zero
  intro x _
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hl,hb⟩ := unpack G (bad S) hp
  apply hb
  intro l hm
  have ht := h l hm
  have he := p.length_support
  constructor <;> intro hh <;> have hh' := hh.length_le <;> simp only [List.length_reverse, he, hl] at hh' <;> omega

theorem marks_bad (M : ℕ) (hu : ∀ x, G.degree x ≤ M) (i : ℕ)
    (B : Finset (V × Sym2 V)) :
    chosen G (bad (marks B)) (i+2) ≤ 4^(i+1)*B.card*M^i := by
  induction i with
  | zero =>
    have hz : chosen G (bad (marks B)) 1 = 0 := by
      apply bad_short
      rintro _ ⟨z,_,u,v,_,l,rfl⟩
      simp
    have h := bad_step G (marks B) 1 M hu
    rw [hz] at h
    have hh := marks_bound G M hu 0 B
    norm_num at h hh ⊢
    omega
  | succ i ih =>
    have h := bad_step G (marks B) (i+2) M hu
    have hh := marks_bound G M hu (i+1) B
    have hp := Nat.mul_le_mul_right (B.card*M^(i+1))
      (show 4 ≤ 4^(i+1) from Nat.le_self_pow (by omega) _)
    rw [pow_succ] at hp hh
    rw [pow_succ _ (i+1),pow_succ M]
    apply h.trans
    nlinarith [Nat.mul_le_mul_left (2*M) ih]

def linkWords (e : Sym2 V) : Set (List V) := {l | ∃ u v, e = s(u,v) ∧ l = [u,v]}

theorem singleton_word (i : ℕ) (w : List V) (a b : V) (t : List V)
    (hw : w = a :: (t ++ [b])) : chosen G {w} i ≤ 1 := by
  rw [chosen_eq,Fintype.sum_eq_single (a,b)]
  · apply card_le_one.mpr
    intro p hp q hq
    have he : p.support = w := (unpack G {w} hp).2
    have he' : q.support = w := (unpack G {w} hq).2
    exact Walk.support_injective (he.trans he'.symm)
  · rintro ⟨x,y⟩ hn
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have he : p.support = w := (unpack G {w} hp).2
    apply hn
    apply Prod.ext
    · rw [← p.head_support]; simp [he,hw]
    · rw [← p.getLast_support]; simp [he,hw]

theorem link_bound (M : ℕ) (hu : ∀ x, G.degree x ≤ M) (i : ℕ) (e : Sym2 V) :
    chosen G (bad (linkWords e)) (i+1) ≤ 4*2^i*M^i := by
  induction i with
  | zero =>
    have hz : chosen G (bad (linkWords e)) 0 = 0 := by
      apply bad_short
      rintro _ ⟨u,v,_,rfl⟩; simp
    have hh : chosen G (linkWords e) 1 ≤ 2 := by
      induction e with | _ a b =>
        have he : linkWords s(a,b) ⊆ ({[a,b]} ∪ {[b,a]} : Set (List V)) := by
          rintro _ ⟨u,v,h,rfl⟩
          rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        apply (chosen_mono G _ (fun _ h _ => he h)).trans
        exact (chosen_union G _ _ _).trans (Nat.add_le_add
          (singleton_word G 1 _ a b [] rfl) (singleton_word G 1 _ b a [] rfl))
    have h := bad_step G (linkWords e) 0 M hu
    rw [hz] at h
    norm_num at h ⊢
    omega
  | succ i ih =>
    have hz : chosen G (linkWords e) (i+1+1) = 0 := by
      apply sum_eq_zero
      intro x _
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hl,u,v,_,he⟩ := unpack G (linkWords e) hp
      have ht := p.length_support
      rw [he,hl] at ht
      simp at ht
    have h := bad_step G (linkWords e) (i+1) M hu
    rw [hz] at h
    rw [pow_succ,pow_succ]
    nlinarith [Nat.mul_le_mul_left (2*M) ih]

/-- Add a pair for each dart so that a repeat of a vertex is also detected. -/
noncomputable def augmented (B : Finset (V × Sym2 V)) :=
  B ∪ (univ : Finset G.Dart).image fun d => (d.fst,s(d.fst,d.snd))

theorem augmented_size (B : Finset (V × Sym2 V)) :
    (augmented G B).card ≤ B.card + 2*G.edgeFinset.card := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  exact card_image_le.trans (by rw [card_univ,dart_card_eq_twice_card_edges])

omit [Fintype V] [DecidableEq V] in
private theorem mark_before {B : Finset (V × Sym2 V)} {x u v : V}
    (h : (x,s(u,v)) ∈ B) (a b : List V) (hx : x ∈ a) :
    ¬ Clear (marks B) (a ++ [u,v] ++ b) := by
  obtain ⟨r,t,rfl⟩ := List.mem_iff_append.mp hx
  intro hc
  have hm : x :: (t ++ [u,v]) ∈ marks B := ⟨_,h,u,v,rfl,t,rfl⟩
  apply (hc _ hm).1
  exact ⟨r,b,by simp⟩

omit [Fintype V] [DecidableEq V] in
private theorem mark_after {B : Finset (V × Sym2 V)} {x u v : V}
    (h : (x,s(u,v)) ∈ B) (a b : List V) (hx : x ∈ b) :
    ¬ Clear (marks B) (a ++ [u,v] ++ b) := by
  obtain ⟨r,t,rfl⟩ := List.mem_iff_append.mp hx
  intro hc
  have hm : x :: (r.reverse ++ [v,u]) ∈ marks B :=
    ⟨_,h,v,u,Sym2.eq_swap,r.reverse,rfl⟩
  apply (hc _ hm).2
  exact ⟨a,t,by simp⟩

omit [Fintype V] [DecidableEq V] in
private theorem mark_split {B : Finset (V × Sym2 V)} {x u v : V}
    (h : (x,s(u,v)) ∈ B) (hn : x ∉ s(u,v)) {w : List V} (he : [u,v] <:+: w)
    (hc : Clear (marks B) w) : x ∉ w := by
  obtain ⟨a,b,rfl⟩ := he
  intro hx
  rcases List.mem_append.mp hx with hx|hx
  · rcases List.mem_append.mp hx with hx|hx
    · exact mark_before h a b hx hc
    · exact hn (by simpa [Sym2.mem_iff] using hx)
  · exact mark_after h a b hx hc

theorem mark_path (B : Finset (V × Sym2 V)) {a b : V} (p : G.Walk a b)
    (hc : Clear (marks (augmented G B)) p.support) : p.IsPath := by
  rw [Walk.isPath_def]
  induction p with
  | nil => simp
  | @cons a y b h q ih =>
    rw [Walk.support_cons,List.nodup_cons]
    refine ⟨?_,ih ?_⟩
    · intro ha
      have hz : (a,s(a,y)) ∈ augmented G B :=
        mem_union_right _ (mem_image_of_mem _ (mem_univ (⟨(a,y),h⟩ : G.Dart)))
      have he : q.support = y :: q.support.tail := by
        cases q <;> simp
      rw [he] at ha
      rw [Walk.support_cons,he] at hc
      exact mark_after hz [] _ ((List.mem_cons.mp ha).resolve_left h.ne) hc
    · intro l hl
      exact ⟨fun hh => (hc l hl).1 (List.infix_cons_iff.mpr (.inr hh)),
        fun hh => (hc l hl).2 (List.infix_cons_iff.mpr (.inr hh))⟩

theorem mark_avoid (B : Finset (V × Sym2 V)) {a b x : V} (p : G.Walk a b)
    (hc : Clear (marks (augmented G B)) p.support)
    {e : Sym2 V} (hx : (x,e) ∈ B) (hn : x ∉ e) (he : e ∈ p.edges) :
    x ∉ p.support := by
  have hz : (x,e) ∈ augmented G B := mem_union_left _ hx
  induction e with | _ u v =>
    rcases Walk.infix_support_iff_mem_edges.mpr he with h|h
    · exact mark_split hz hn h hc
    · rw [Sym2.eq_swap] at hz hn
      exact mark_split hz hn h hc

end FixedStretch
