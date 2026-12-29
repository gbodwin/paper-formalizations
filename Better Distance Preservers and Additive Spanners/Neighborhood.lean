import Coefficient

namespace Better
open Finset
variable {V : Type*} [Fintype V]

/-- Lemma 9, denominators cleared. Both thresholds are half the average degree.
The neighbor finsets are expressed by adjacency filters to avoid local instances. -/
theorem average_neighbors [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ x : V, ∃ S : Finset V,
      (∀ y ∈ S, G.Adj x y) ∧
      (∑ v, G.degree v) ≤ 2*Fintype.card V*S.card ∧
      ∀ y ∈ S, (∑ v, G.degree v) ≤ 2*Fintype.card V*G.degree y := by
  classical
  let A := arcs G
  let n := Fintype.card V
  have fiber (x : V) : (A.filter (fun p => p.1 = x)).card = G.degree x := by
    have eq : A.filter (fun p => p.1 = x) = {x} ×ˢ G.neighborFinset x := by
      ext ⟨u,v⟩
      simp only [A,mem_filter,mem_arcs,mem_product,mem_singleton,SimpleGraph.mem_neighborFinset]
      grind
    rw [eq,card_product,card_singleton,one_mul,G.card_neighborFinset_eq_degree]
  have sum : (∑ v, G.degree v) = A.card := by
    rw [card_eq_sum_card_fiberwise (s := A) (t := univ) (f := Prod.fst) (fun _ _ => mem_univ _)]
    exact sum_congr rfl (fun v _ => (fiber v).symm)
  simp only [sum]
  by_cases zero : A.card = 0
  · exact ⟨Classical.arbitrary V,∅,by simp,by omega,by simp⟩
  let k := (A.card-1)/(2*n)
  have hn : 0 < n := Fintype.card_pos
  have lo : 2*n*k < A.card := by
    have := Nat.mul_div_le (A.card-1) (2*n)
    unfold k
    omega
  have hi : A.card ≤ 2*n*(k+1) := by
    have := Nat.mod_add_div (A.card-1) (2*n)
    have := Nat.mod_lt (A.card-1) (by omega : 0 < 2*n)
    rw [mul_add,mul_one]
    unfold k
    omega
  let good := fun p : V × V => k < G.degree p.2
  let T := A.filter good
  have small : (A.filter (fun p => ¬good p)).card ≤ n*k := by
    apply fiber_limit _ Prod.snd
    intro v
    by_cases h : k < G.degree v
    · rw [filter_eq_empty_iff.mpr (by
        intro p hp eq
        apply (mem_filter.mp hp).2
        unfold good
        rwa [eq]), card_empty]
      exact Nat.zero_le _
    apply le_trans _ (le_of_not_gt h)
    rw [← fiber v]
    apply card_le_card_of_injOn Prod.swap
    · rintro ⟨x,y⟩ p
      obtain ⟨p,eq⟩ := mem_filter.mp p
      exact mem_filter.mpr ⟨mem_arcs.mpr (mem_arcs.mp (mem_filter.mp p).1).symm,eq⟩
    · intro p _ q _ eq
      simpa using congrArg Prod.swap eq
  have heavy : ∃ x, k < (T.filter (fun p => p.1 = x)).card := by
    by_contra! bad
    have h : T.card ≤ n*k := fiber_limit T Prod.fst k bad
    have eq := card_filter_add_card_filter_not (s := A) good
    change T.card + _ = _ at eq
    rw [mul_assoc, two_mul] at lo
    omega
  obtain ⟨x,hx⟩ := heavy
  let U := T.filter (fun p => p.1 = x)
  have sz : (U.image Prod.snd).card = U.card := by
    apply card_image_of_injOn
    intro a ha c hq e
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hq).2.symm) e
  refine ⟨x,U.image Prod.snd,?_,by rw [sz];exact hi.trans (Nat.mul_le_mul_left _ hx),?_⟩
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨h,e⟩ := mem_filter.mp hp
    rw [← e]
    exact mem_arcs.mp (mem_filter.mp h).1
  intro y hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  exact hi.trans (Nat.mul_le_mul_left _ (mem_filter.mp (mem_filter.mp hp).1).2)
end Better
