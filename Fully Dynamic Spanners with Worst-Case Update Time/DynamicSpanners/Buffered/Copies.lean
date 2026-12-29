import DynamicSpanners.Buffered.Shared

namespace DynamicSpanners.Buffered
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] [Fintype V]

def copies (T : Finset (List V)) : ℕ → Finset (List (List V))
  | 0 => {[]}
  | r+1 => (T ×ˢ copies T r).map consMap

omit [Fintype V] [LinearOrder V] in
theorem copies_size (T : Finset (List V)) (r : ℕ) : (copies T r).card = T.card^r := by
  induction r with
  | zero => simp [copies]
  | succ r ih => rw [copies,card_map,card_product,ih,Nat.pow_succ']

omit [Fintype V] [LinearOrder V] in
theorem all_late {T : Finset (List V)} {D : List V → Prop} [DecidablePred D] {q : ℕ}
    (h : q*(T.filter D).card ≤ T.card) (r : ℕ) :
    q^r*((copies T r).filter fun us => ∀ xs ∈ us, D xs).card ≤ (copies T r).card := by
  have sub (r : ℕ) : (copies T r).filter (fun us => ∀ xs ∈ us, D xs) ⊆ copies (T.filter D) r := by
    induction r with
    | zero => exact filter_subset ..
    | succ r ih =>
      intro us e
      obtain ⟨m,w⟩ := mem_filter.mp e
      rw [copies] at m ⊢
      obtain ⟨⟨xs,ys⟩,b,rfl⟩ := mem_map.mp m
      obtain ⟨a,c⟩ := mem_product.mp b
      exact mem_map.mpr ⟨(xs,ys),mem_product.mpr ⟨mem_filter.mpr ⟨a,w _ (List.mem_cons_self ..)⟩,
        ih (mem_filter.mpr ⟨c,fun _ z => w _ (List.mem_cons_of_mem _ z)⟩)⟩,rfl⟩
  apply (Nat.mul_le_mul_left _ (card_le_card (sub r))).trans
  rw [copies_size,copies_size,← Nat.mul_pow]
  exact Nat.pow_le_pow_left h r

omit [Fintype V] [LinearOrder V] in
theorem mem_bad_iff {I : Type*} {T : Finset (List I)} {P : List I → Prop} {a : List I} :
    a ∈ bad T P ↔ a ∈ T ∧ ¬ P a := mem_filter

omit [Fintype V] [LinearOrder V] in
theorem any_wrong {T : Finset (List V)} {P : List V → Prop} {x n : ℕ}
    (h : x*(bad T P).card ≤ n*T.card) (r : ℕ) :
    x*(bad (copies T r) fun us => ∀ xs ∈ us, P xs).card ≤ r*n*(copies T r).card := by
  induction r with
  | zero => simp [bad,copies,filter_singleton]
  | succ r ih =>
    let A := copies T r
    let C := bad A fun us => ∀ xs ∈ us, P xs
    have sub : bad (copies T (r+1)) (fun us => ∀ xs ∈ us, P xs) ⊆
        (bad T P ×ˢ A).map consMap ∪ (T ×ˢ C).map consMap := by
      intro us e
      obtain ⟨m,w⟩ := mem_bad_iff.mp e
      rw [copies] at m
      obtain ⟨⟨xs,ys⟩,b,rfl⟩ := mem_map.mp m
      obtain ⟨a,c⟩ := mem_product.mp b
      by_cases y : P xs
      · refine mem_union.mpr (.inr (mem_map.mpr ⟨(xs,ys),mem_product.mpr
          ⟨a,mem_bad_iff.mpr ⟨c,?_⟩⟩,rfl⟩))
        intro z
        apply w
        change ∀ i ∈ xs::ys, P i
        simpa using And.intro y z
      · exact mem_union.mpr (.inl (mem_map.mpr ⟨(xs,ys),mem_product.mpr
          ⟨mem_bad_iff.mpr ⟨a,y⟩,c⟩,rfl⟩))
    apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..))).trans
    rw [copies,card_map,card_map,card_map,card_product,card_product,card_product]
    calc
      _ = x*(bad T P).card*A.card + T.card*(x*C.card) := by ring
      _ ≤ n*T.card*A.card + T.card*(r*n*A.card) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_left _ ih)
      _ = _ := by unfold A; ring

variable (E : ℕ → V × V) (W d x B : ℕ)

def Ready (t : ℕ) (xs : List V) :=
  debt E (draws (Fintype.card V) x W) B xs t = 0

/-- Publish a pointer to the first server that has processed the entire prefix.
No test of graph distances or hitting is used. -/
noncomputable def publish (g : Graph V) (t : ℕ) : List (List V) → Graph V
  | [] => ∅
  | xs::us => if Ready E W x B t xs then result W d x xs g else publish g t us

def Good (g : Graph V) (t : ℕ) (us : List (List V)) :=
  (∃ xs ∈ us, Ready E W x B t xs) ∧ ∀ xs ∈ us, Covers 5 g (result W d x xs g)

theorem publish_ok (g : Graph V) (t : ℕ) (us : List (List V))
    (ok : Good E W d x B g t us) :
    let n := Fintype.card V
    let A := publish E W d x B g t us
    Sub A g ∧ Covers 5 g A ∧ A.card ≤ n + (draws n x W + draws n x d)^2 + n*d := by
  induction us with
  | nil => simp [Good] at ok
  | cons xs us ih =>
    rw [publish]
    split
    · refine ⟨shared_sub ..,ok.2 _ (List.mem_cons_self ..),(shared_size ..).trans ?_⟩
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.pow_le_pow_left
        (Nat.add_le_add (sample_size ..) (sample_size ..)) 2) _) _
    next no =>
      apply ih
      simp only [Good,List.forall_mem_cons] at ok
      exact ⟨by simpa [no] using ok.1,ok.2.2⟩

theorem reliability (g : Graph V) (t b r q N : ℕ) (ht : t < 2^b)
    (pos : 0 < B) (work : q * (b * (4*draws (Fintype.card V) x W)) ≤ B)
    (amp : 2*N ≤ q^r) (hit : 2*N*(r*(Fintype.card V + Fintype.card V)) ≤ 2^x) :
    let U := copies (tapes V (x * (Fintype.card V + 1))) r
    N * (bad U (Good E W d x B g t)).card ≤ U.card := by
  intro U
  let n := Fintype.card V
  let T := tapes V (x*(n+1))
  let D := fun xs => 0 < debt E (draws n x W) B xs t
  let P := fun xs => Covers 5 g (result W d x xs g)
  let C := U.filter fun us => ∀ xs ∈ us, D xs
  let A := bad U fun us => ∀ xs ∈ us, P xs
  have once : q * (T.filter D).card ≤ T.card := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_left_comm]
    refine (Nat.mul_le_mul_left _ (queue_bound E (draws n x W) B (x*(n+1)) t b ht)).trans ?_
    rw [← Nat.mul_assoc b,← Nat.mul_assoc q]
    exact Nat.mul_le_mul_right _ work
  have late : 2*N*C.card ≤ U.card :=
    (Nat.mul_le_mul_right _ amp).trans (all_late (D := D) (q := q) (T := T) once r)
  have wrong : 2*N*A.card ≤ U.card := by
    have a := any_wrong (shared_reliable W d x g) r
    by_cases h : 0 < r*(n+n)
    · apply Nat.le_of_mul_le_mul_left _ h
      rw [← Nat.mul_assoc,Nat.mul_comm (r*(n+n))]
      exact (Nat.mul_le_mul_right _ hit).trans a
    · have z : r*(n+n) = 0 := by omega
      change 2^x*A.card ≤ r*(n+n)*U.card at a
      rw [z,Nat.zero_mul] at a
      have zero : A.card = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left a
        (Nat.pow_pos (by decide : 0 < 2)))
      rw [zero,Nat.mul_zero]; exact Nat.zero_le _
  have sub : bad U (Good E W d x B g t) ⊆ C ∪ A := by
    intro us h
    obtain ⟨mem,no⟩ := mem_bad_iff.mp h
    by_cases yes : ∀ xs ∈ us, P xs
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem,fun xs m =>
        Nat.pos_of_ne_zero fun z => no ⟨⟨xs,m,z⟩,yes⟩⟩))
    · exact mem_union.mpr (.inr (mem_bad_iff.mpr ⟨mem,yes⟩))
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..))).trans
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at late wrong
  omega

/-- All post-update snapshots in a finite oblivious stream. -/
theorem simultaneous (g : ℕ → Graph V) (M b r q a : ℕ) (len : M < 2^b)
    (pos : 0 < B) (work : q * (b * (4*draws (Fintype.card V) x W)) ≤ B)
    (amp : 2*((Fintype.card V)^a*M) ≤ q^r)
    (hit : 2*((Fintype.card V)^a*M)*(r*(Fintype.card V + Fintype.card V)) ≤ 2^x) :
    let U := copies (tapes V (x * (Fintype.card V + 1))) r
    (Fintype.card V)^a * (bad U fun us => ∀ i < M, Good E W d x B (g (i+1)) (i+1) us).card ≤ U.card := by
  intro U
  let n := Fintype.card V
  let F := fun i => bad U (Good E W d x B (g (i+1)) (i+1))
  by_cases h : 0 < M
  · have sub : (bad U fun us => ∀ i < M, Good E W d x B (g (i+1)) (i+1) us) ⊆
        (range M).biUnion F := by
      intro us a
      obtain ⟨m,w⟩ := mem_bad_iff.mp a
      push Not at w
      obtain ⟨i,b,f⟩ := w
      exact mem_biUnion.mpr ⟨i,mem_range.mpr b,mem_bad_iff.mpr ⟨m,f⟩⟩
    apply Nat.le_of_mul_le_mul_left _ h
    rw [← Nat.mul_assoc,Nat.mul_comm M (Fintype.card V ^ a)]
    apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
    rw [mul_sum]
    have estimate (i) (hi : i ∈ range M) : n^a*M*(F i).card ≤ U.card :=
      reliability E W d x B _ _ b r q _ (lt_of_le_of_lt (mem_range.mp hi) len) pos work amp hit
    exact (sum_le_sum estimate).trans (by simp)
  · have z : M = 0 := by omega
    simp [bad,z]

end DynamicSpanners.Buffered
