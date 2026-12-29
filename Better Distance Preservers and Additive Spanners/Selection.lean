import Potential
namespace Better.Balls
open Finset
open scoped Classical
variable {V : Type*} [Fintype V]

noncomputable def survivors (G : SimpleGraph V) (p : V → ℝ) (T : Finset V) (x : V) :=
  by
    classical
    exact T.filter fun y => Disjoint (realBall G x (p x)) (realBall G y (p y))

/-- Maximal remaining real potential, followed by deletion of exactly the
intersecting balls. Ties are free at each step. -/
inductive Select (G : SimpleGraph V) (p : V → ℝ) : Finset V → Finset V → Prop
  | done : Select G p ∅ ∅
  | pick {T S : Finset V} {x : V} (inT : x ∈ T)
      (top : ∀ y ∈ T, p y ≤ p x) (next : Select G p (survivors G p T x) S) :
      Select G p T (insert x S)

theorem select_exists (G : SimpleGraph V) (p : V → ℝ) (T : Finset V) :
    ∃ S, Select G p T S := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e|ne
    · subst T; exact ⟨_,.done⟩
    obtain ⟨x,hx,top⟩ := exists_max_image T p ne
    have proper : survivors G p T x ⊂ T := by
      refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨x,hx,?_⟩
      exact fun h => disjoint_left.mp (mem_filter.mp h).2 center center
    obtain ⟨S,run⟩ := ih _ proper
    exact ⟨_,.pick hx top run⟩

theorem Select.spec {G : SimpleGraph V} {p : V → ℝ} {T S : Finset V}
    (run : Select G p T S) (pos : ∀ x, 0 ≤ p x) :
    S ⊆ T ∧ (S : Set V).PairwiseDisjoint (fun x => realBall G x (p x)) ∧
    ∀ y ∈ T, ∃ x ∈ S, y ∈ realBall G x (2*p x) := by
  induction run with
  | done => simp
  | @pick T S x hx top _ ih =>
    obtain ⟨sub,d,c⟩ := ih
    refine ⟨insert_subset hx (Subset.trans sub (filter_subset _ _)),?_,?_⟩
    · rw [coe_insert]
      exact d.insert (fun y hy _ => (mem_filter.mp (sub hy)).2)
    intro y hy
    by_cases h : Disjoint (realBall G x (p x)) (realBall G y (p y))
    · obtain ⟨v,hv,hvy⟩ := c y (mem_filter.mpr ⟨hy,h⟩)
      exact ⟨_,mem_insert_of_mem hv,hvy⟩
    rw [disjoint_left] at h
    push Not at h
    obtain ⟨z,hz,hz'⟩ := h
    have b := in_ball.mp hz'
    rw [SimpleGraph.edist_comm] at b
    refine ⟨x,mem_insert_self _ _,in_ball.mpr (combine (in_ball.mp hz) b ?_)⟩
    have l := Nat.floor_mono (top y hy)
    have u := (floor_scales (pos x)).1
    omega

def LiteralCover (G : SimpleGraph V) (β : ℝ) (a : ℕ) (S : Finset V) (R : V → ℕ) :=
  ∃ t : V → ℕ, (∀ x, StopAt G x β a (t x) ∧ (4^(t x))^a ≤ Fintype.card V) ∧
    Select G (fun x => β*4^(t x)) univ S ∧ ∀ x, R x = ⌊2*(β*4^(t x))⌋₊

theorem literal_exists (G : SimpleGraph V) (β : ℝ) {a : ℕ} (ha : 0 < a) :
    ∃ S R, LiteralCover G β a S R := by
  choose t ht using fun x => first_stop G x β ha
  obtain ⟨S,hs⟩ := select_exists G (fun x => β*4^(t x)) univ
  exact ⟨S,_,t,ht,hs,fun _ => rfl⟩

theorem LiteralCover.spec {G : SimpleGraph V} {β : ℝ} {a D : ℕ} {S : Finset V} {R : V → ℕ}
    (run : LiteralCover G β a S R) (bp : 1 ≤ β)
    (dil : ∀ d : ℕ, d^a ≤ Fintype.card V → d ≤ D) :
    (∀ x, β ≤ (R x:ℝ) ∧ (R x:ℝ) ≤ 2*β*D) ∧
    (∀ y, ∃ x ∈ S, y ∈ ball G x (R x)) ∧
    (∑ x ∈ S, (ball G x (2*R x)).card) ≤ 4^a * Fintype.card V ∧
    ∃ t : V → ℕ, (∀ x, R x = ⌊2*(β*4^(t x))⌋₊) ∧
      (∑ x ∈ S, (realBall G x (4*(β*4^(t x)))).card) ≤ 4^a * Fintype.card V := by
  classical
  obtain ⟨t,ht,hs,eq⟩ := run
  let p := fun x => β*4^(t x)
  have be : 0 < β := by linarith
  have pos (x : V) : 0 ≤ p x := by unfold p;positivity
  obtain ⟨_,disj,cover⟩ := hs.spec pos
  have raw : (∑ x ∈ S, (realBall G x (4*p x)).card) ≤ 4^a * Fintype.card V := by
    have c := card_le_univ (S.biUnion fun x => realBall G x (p x))
    rw [card_biUnion disj] at c
    apply le_trans _ (Nat.mul_le_mul_left (4^a) c)
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [show 4*p x = β*4^(t x+1) by unfold p;ring]
    exact (ht x).1.1
  refine ⟨?_,?_,?_,t,eq,raw⟩
  · intro x
    rw [eq]
    have d : (4:ℝ)^(t x) ≤ D := by exact_mod_cast dil _ (ht x).2
    have four : (1:ℝ) ≤ 4^(t x) := one_le_pow₀ (by norm_num)
    constructor
    · nlinarith [Nat.lt_floor_add_one (2*(β*4^(t x)))]
    · exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  · intro y
    obtain ⟨x,hx,h⟩ := cover y (mem_univ _)
    exact ⟨x,hx,by rw [eq];exact h⟩
  apply le_trans _ raw
  apply sum_le_sum
  intro x _
  rw [eq]
  exact card_le_card (ball_mono (floor_scales (pos x)).2.1)
end Better.Balls
