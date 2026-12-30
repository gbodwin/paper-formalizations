import OnlineReachabilityPreservers.SectionFourThreshold

/-! The greedy preassignment observation after Theorem 15.
Both costs in the stability hypothesis use the same reference edge set. -/
namespace OnlineReachabilityPreservers.SectionFour
open Finset
variable {V : Type*} [LinearOrder V] (choose : PathRule V)

def Stable : Prop :=
  ∀ A A' : Arcs V, A ⊆ A' → ∀ d,
    (pathArcs (choose A' d) \ A).card ≤ (pathArcs (choose A d) \ A).card

def Greedy (T : List (V × V)) : Prop :=
  ∀ U d W, T = U ++ d :: W → ∀ e ∈ W,
    let A := runRule choose ∅ U
    (pathArcs (choose A e) \ A).card ≤ (pathArcs (choose A d) \ A).card

private theorem grows (H : Arcs V) (T : List (V × V)) : H ⊆ runRule choose H T := by
  induction T generalizing H with
  | nil => exact Subset.rfl
  | cons _ _ ih => exact subset_union_left.trans (ih _)

private theorem after (H : Arcs V) (B W : List (V × V)) (d : V × V) (mem : d ∈ B ++ W) :
    pathArcs (assignedPath choose H (B ++ W) d) ⊆ runRule choose H B ∨
    (d ∈ W ∧ ∃ A', runRule choose H B ⊆ A' ∧ assignedPath choose H (B ++ W) d = choose A' d) := by
  induction B generalizing H with
  | nil =>
    right
    refine ⟨by simpa using mem,?_⟩
    simp only [List.nil_append,runRule,List.foldl_nil]
    clear mem
    induction W generalizing H with
    | nil => exact ⟨H,Subset.rfl,rfl⟩
    | cons x xs ih =>
      by_cases same : x = d
      · subst x
        exact ⟨H,Subset.rfl,by simp [assignedPath]⟩
      obtain ⟨A',sub,eq⟩ := ih (H ∪ pathArcs (choose H x))
      exact ⟨A',subset_union_left.trans sub,by simpa only [assignedPath,ite_eq_right same] using eq⟩
  | cons x xs ih =>
    by_cases same : x = d
    · subst x
      left
      simp only [List.cons_append,assignedPath,ite_true]
      exact subset_union_right.trans (grows choose _ _)
    have smaller : d ∈ xs ++ W := (List.mem_cons.mp mem).resolve_left (Ne.symm same)
    simpa only [List.cons_append,assignedPath,ite_eq_right same,runRule,List.foldl_cons] using
      ih (H ∪ pathArcs (choose H x)) smaller

theorem greedy_preassignment (stable : Stable choose) (p F : ℕ) (hp : 0 < p)
    (T : List (V × V)) (greedy : Greedy choose T)
    (budget : (runRule choose ∅ (T.take p)).card ≤ F)
    (P : Arcs V) (covered : ∀ d ∈ P, d ∈ T) (count : P.card ≤ p) :
    (P.biUnion fun d => pathArcs (assignedPath choose ∅ T d)).card ≤ 2 * F := by
  let B := T.take p
  let W := T.drop p
  have split : B ++ W = T := List.take_append_drop p T
  let A := runRule choose ∅ B
  let R d := pathArcs (assignedPath choose ∅ T d)
  have cheap (d) (m : d ∈ P) : p * (R d \ A).card ≤ F := by
    have h := after choose ∅ B W d (split.symm ▸ covered d m)
    rw [split] at h
    rcases h with bought | ⟨late,A',sub,eq⟩
    · simp [sdiff_eq_empty_iff_subset.mpr (show R d ⊆ A from bought)]
    have len : B.length = p := by
      have long : p ≤ T.length := by
        by_contra! small
        have nil : W = [] := List.drop_eq_nil_of_le small.le
        simp [nil] at late
      exact (List.length_take ..).trans (min_eq_left long)
    by_contra! large
    have steps : Eligible choose p F B := by
      intro U e Y hB
      let C := runRule choose ∅ U
      have subCA : C ⊆ A := by
        unfold A
        rw [hB,runRule,List.foldl_append]
        exact grows choose C (e :: Y)
      have high := greedy U e (Y ++ W) (by rw [← split,hB,List.append_assoc]; rfl) d
        (List.mem_append_right _ late)
      apply large.trans_le
      apply Nat.mul_le_mul_left
      unfold R
      rw [eq]
      exact (card_le_card (sdiff_subset_sdiff Subset.rfl subCA)).trans
        ((stable C A' (subCA.trans sub) d).trans high)
    have contradiction := spent choose p F steps (by intro h; rw [h,List.length_nil] at len; omega)
    rw [len] at contradiction
    exact contradiction.not_ge (Nat.mul_le_mul_left p budget)
  have total : ∑ d ∈ P, (R d \ A).card ≤ F := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_sum]
    exact (sum_le_sum (g := fun _ => F) cheap).trans (by simpa using Nat.mul_le_mul_right F count)
  have inc : P.biUnion R ⊆ A ∪ P.biUnion (fun d => R d \ A) := by
    intro e he
    by_cases m : e ∈ A
    · exact mem_union_left _ m
    obtain ⟨d,hd,h⟩ := mem_biUnion.mp he
    exact mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_sdiff.mpr ⟨h,m⟩⟩)
  exact (card_le_card inc).trans ((card_union_le ..).trans
    ((Nat.add_le_add budget (card_biUnion_le.trans total)).trans_eq (by omega)))

end OnlineReachabilityPreservers.SectionFour
