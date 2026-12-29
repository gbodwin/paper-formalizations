import Better.Upper

namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V]

noncomputable def ball (G : SimpleGraph V) (x : V) (r : ℕ) : Finset V := by
  classical
  exact univ.filter (fun y => G.edist x y ≤ r)

noncomputable def layer (G : SimpleGraph V) (x : V) (r : ℕ) : Finset V := by
  classical
  exact univ.filter (fun y => G.edist x y = r)

variable {G : SimpleGraph V} {x y : V} {r s : ℕ}

@[simp] theorem in_ball : y ∈ ball G x r ↔ G.edist x y ≤ r := by
  classical simp [ball]

@[simp] theorem in_layer : y ∈ layer G x r ↔ G.edist x y = r := by
  classical simp [layer]

theorem ball_mono (h : r ≤ s) : ball G x r ⊆ ball G x s :=
  fun _ hm => in_ball.mpr ((in_ball.mp hm).trans (ENat.natCast_le_natCast.mpr h))

theorem center : x ∈ ball G x r := by simp

theorem growth (G : SimpleGraph V) (x : V) (β c : ℕ) (hc : 1 < c) :
    ∃ t : ℕ, c^t ≤ Fintype.card V ∧
      (ball G x (4*(β*4^t))).card ≤ c*(ball G x (β*4^t)).card := by
  classical
  let f := fun t : ℕ => (ball G x (β*4^t)).card
  have accum (t : ℕ) (bad : ∀ i < t, ¬ f (i+1) ≤ c*f i) : c^t ≤ f t := by
    induction t with
    | zero =>
      rw [pow_zero]
      exact card_pos.mpr ⟨x,center⟩
    | succ t ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ (ih (fun i h => bad i (by omega)))).trans
        (Nat.le_of_not_ge (bad t (by omega)))
  have ex : ∃ t, f (t+1) ≤ c*f t := by
    by_contra! h
    let n := Fintype.card V
    have b := accum n (fun i _ => (h i).not_ge)
    exact (Nat.lt_pow_self hc).not_ge (b.trans (card_le_univ _))
  let t := Nat.find ex
  refine ⟨t,(accum t (fun _ hi => Nat.find_min ex hi)).trans (card_le_univ _),?_⟩
  rw [show 4*(β*4^t) = β*4^(t+1) by ring]
  exact Nat.find_spec ex

theorem greedy (G : SimpleGraph V) (r : V → ℕ) (T : Finset V) :
    ∃ S ⊆ T, (S : Set V).PairwiseDisjoint (fun x => ball G x (r x)) ∧
      ∀ y ∈ T, ∃ x ∈ S, y ∈ ball G x (2*r x) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e|ne
    · subst T
      exact ⟨∅,Subset.refl _,by simp,by simp⟩
    obtain ⟨x,hx,maximal⟩ := exists_max_image T r ne
    let B := fun v => ball G v (r v)
    let U := T.filter (fun y => Disjoint (B x) (B y))
    have sub : U ⊆ T := filter_subset _ _
    have proper : U ⊂ T := by
      apply (ssubset_iff_of_subset sub).mpr
      exact ⟨x,hx,fun h => disjoint_left.mp (mem_filter.mp h).2 center center⟩
    obtain ⟨S,hs,disj,cover⟩ := ih U proper
    refine ⟨insert x S,insert_subset hx (Subset.trans hs sub),?_,?_⟩
    · rw [coe_insert]
      exact disj.insert (fun y hy _ => (mem_filter.mp (hs hy)).2)
    · intro y hy
      by_cases h : Disjoint (B x) (B y)
      · obtain ⟨v,hv,hvy⟩ := cover y (mem_filter.mpr ⟨hy,h⟩)
        exact ⟨v,mem_insert_of_mem hv,hvy⟩
      rw [disjoint_left] at h
      push Not at h
      obtain ⟨z,hz,hz'⟩ := h
      refine ⟨x,mem_insert_self _ _,in_ball.mpr ?_⟩
      have a := in_ball.mp hz
      have b := in_ball.mp hz'
      rw [SimpleGraph.edist_comm] at b
      have hsum := (G.edist_triangle (u := x) (v := z) (w := y)).trans (add_le_add a b)
      apply hsum.trans
      rw [← Nat.cast_add]
      exact ENat.natCast_le_natCast.mpr (by have := maximal y hy; omega)

/-- Lemma 13. With c = 4^a the dilation factor 4^t at each selected center
has a-th power at most n. The doubled-radius volume sum has no n^ε loss. -/
theorem lemma_thirteen (G : SimpleGraph V) (β a : ℕ) (ha : 0 < a) :
    ∃ (S : Finset V) (R : V → ℕ),
      (∀ x ∈ S, ∃ d : ℕ, 1 ≤ d ∧ d^a ≤ Fintype.card V ∧ R x = 2*(β*d)) ∧
      (∀ y, ∃ x ∈ S, y ∈ ball G x (R x)) ∧
      (∑ x ∈ S, (ball G x (2*R x)).card) ≤ 4^a * Fintype.card V := by
  classical
  have hc : 1 < 4^a := one_lt_pow₀ (by decide) ha.ne'
  choose t ht hs using fun x => growth G x β (4^a) hc
  let r := fun v => β*4^(t v)
  obtain ⟨S,_,disj,cover⟩ := greedy G r univ
  refine ⟨S,fun x => 2*r x,?_,fun y => cover y (mem_univ _),?_⟩
  · intro x _
    refine ⟨4^(t x),Nat.one_le_pow _ _ (by decide),?_,rfl⟩
    rw [← pow_mul,Nat.mul_comm, pow_mul]
    exact ht x
  · have b := card_le_univ (S.biUnion fun x => ball G x (r x))
    rw [card_biUnion disj] at b
    apply le_trans _ (Nat.mul_le_mul_left (4^a) b)
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [show 2*(2*r x) = 4*r x by ring]
    exact hs x
end Better.Balls
