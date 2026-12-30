import OnlineReachabilityPreservers.KnownBudget

/-! Section 4. Any sequence of fresh purchases strictly above the
threshold suffices. The order of eligible choices is unrestricted. -/
namespace OnlineReachabilityPreservers.SectionFour
open Finset
variable {V : Type*} [LinearOrder V] (choose : PathRule V) (p F : ℕ)

def Eligible (T : List (V × V)) : Prop :=
  ∀ U d W, T = U ++ d :: W →
    let A := runRule choose ∅ U
    F < p * (pathArcs (choose A d) \ A).card

theorem spent {T : List (V × V)} (steps : Eligible choose p F T)
    (live : T ≠ []) : T.length * F < p * (runRule choose ∅ T).card := by
  induction T using List.reverseRecOn with
  | nil => contradiction
  | append_singleton T d ih =>
    let A := runRule choose ∅ T
    have price := steps T d [] rfl
    change F < p * (pathArcs (choose A d) \ A).card at price
    have prior : T.length * F ≤ p * A.card := by
      by_cases empty : T = []
      · simp [empty]
      exact (ih (fun U e W h => steps U e (W ++ [d]) (by rw [h,List.append_assoc]; rfl)) empty).le
    have eq : (runRule choose ∅ (T ++ [d])).card = (pathArcs (choose A d) \ A).card + A.card := by
      rw [card_sdiff_add_card,union_comm]
      simp [runRule,A,List.foldl_append]
    rw [eq,Nat.mul_add,List.length_append,List.length_singleton,Nat.succ_mul,add_comm]
    exact Nat.add_lt_add_of_lt_of_le price prior

theorem fewer (Q : Arcs V) (hp : 0 < p)
    (budget : ∀ U : List (V × V), U.Nodup → (∀ d ∈ U, d ∈ Q) → U.length ≤ p →
      (runRule choose ∅ U).card ≤ F)
    {T : List (V × V)} (fresh : T.Nodup) (allowed : ∀ d ∈ T, d ∈ Q)
    (steps : Eligible choose p F T) : T.length < p := by
  by_contra! long
  have len : (T.take p).length = p := by rw [List.length_take,min_eq_left long]
  have first : Eligible choose p F (T.take p) := by
    intro U d W eq
    apply steps U d (W ++ T.drop p)
    change T = U ++ ((d :: W) ++ T.drop p)
    rw [← List.append_assoc]
    rw [← eq,List.take_append_drop]
  have overspent := spent choose p F first (by intro h; rw [h,List.length_nil] at len; omega)
  rw [len] at overspent
  exact overspent.not_ge (Nat.mul_le_mul_left _ (budget (T.take p) fresh.take (fun d h =>
    allowed d (List.mem_of_mem_take h)) len.le))

theorem finalized (H : Arcs V) (T : List (V × V)) (d : V × V) :
    let A := runRule choose H T
    pathArcs (assignedPath choose H T d) ⊆ A ∨
      (d ∉ T ∧ assignedPath choose H T d = choose A d) := by
  induction T generalizing H with
  | nil => exact Or.inr ⟨by simp,rfl⟩
  | cons x T ih =>
    by_cases eq : x = d
    · subst x
      left
      simp only [assignedPath,ite_true]
      have more (U : List (V × V)) (A : Arcs V) : A ⊆ runRule choose A U := by
        induction U generalizing A with
        | nil => exact Subset.rfl
        | cons a U h => exact subset_union_left.trans (h _)
      exact subset_union_right.trans (more T _)
    simpa only [assignedPath,ite_eq_right eq,List.mem_cons,or_iff_right (Ne.symm eq),runRule,
      List.foldl_cons] using ih (H ∪ pathArcs (choose H x))

theorem anyChoice (Q : Arcs V) (hp : 0 < p)
    (budget : ∀ U : List (V × V), U.Nodup → (∀ d ∈ U, d ∈ Q) → U.length ≤ p →
      (runRule choose ∅ U).card ≤ F)
    {T : List (V × V)} (fresh : T.Nodup) (allowed : ∀ d ∈ T, d ∈ Q)
    (steps : Eligible choose p F T)
    (stop : ∀ d ∈ Q, d ∉ T → let A := runRule choose ∅ T
        p * (pathArcs (choose A d) \ A).card ≤ F) :
    T.length < p ∧ ∀ P ⊆ Q, P.card ≤ p →
      (P.biUnion fun d => pathArcs (assignedPath choose ∅ T d)).card ≤ 2 * F := by
  have short := fewer choose p F Q hp budget fresh allowed steps
  refine ⟨short,?_⟩
  intro P sub count
  let A := runRule choose ∅ T
  let R d := pathArcs (assignedPath choose ∅ T d)
  have cheap (d) (m : d ∈ P) : p * (R d \ A).card ≤ F := by
    rcases finalized choose ∅ T d with h|⟨miss,eq⟩
    · simp [sdiff_eq_empty_iff_subset.mpr (show R d ⊆ A from h)]
    unfold R
    rw [eq]
    exact stop d (sub m) miss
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
    ((Nat.add_le_add (budget T fresh allowed short.le) (card_biUnion_le.trans total)).trans_eq (by omega)))

end OnlineReachabilityPreservers.SectionFour
