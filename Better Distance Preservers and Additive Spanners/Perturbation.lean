import PrintedScale
namespace Better.Ties
open Finset Balls
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y z : V} {a b n : ℕ}

theorem binary_sub {A B : Finset ℕ}
    (eq : ∑ i ∈ A, 2^i = ∑ i ∈ B, (2:ℕ)^i) : A ⊆ B := by
  classical
  let S := A \ B
  let T := B \ A
  have same : ∑ i ∈ S, 2^i = ∑ i ∈ T, (2:ℕ)^i := by
    have e := sum_sdiff (f := fun i : ℕ => (2:ℕ)^i) (inter_subset_left (s₁ := A) (s₂ := B))
    have f := sum_sdiff (f := fun i : ℕ => (2:ℕ)^i) (inter_subset_right (s₁ := A) (s₂ := B))
    rw [show A \ (A ∩ B) = S by ext; simp [S]] at e
    rw [show B \ (A ∩ B) = T by ext; simp [T]] at f
    omega
  have step (C D : Finset ℕ) (i : ℕ) (hi : i ∈ C) (le : ∀ j ∈ D, j < i) :
      (∑ j ∈ D, (2:ℕ)^j) < ∑ j ∈ C, (2:ℕ)^j := by
    have sub : D ⊆ range i := fun j h => mem_range.mpr (le j h)
    calc
      _ ≤ ∑ j ∈ range i, (2:ℕ)^j := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ < 2^i := by
        rw [Nat.geomSum_eq (by decide : 2 ≤ 2)]
        simp only [Nat.reduceSub,Nat.div_one]
        have : 0 < 2^i := by positivity
        omega
      _ ≤ _ := single_le_sum (f := fun j => (2:ℕ)^j) (fun _ _ => Nat.zero_le _) hi
  intro j hj
  by_contra out
  obtain ⟨i,hi,top⟩ := exists_max_image (S ∪ T) id
    ⟨j,mem_union_left _ (mem_sdiff.mpr ⟨hj,out⟩)⟩
  rcases mem_union.mp hi with l|r
  · apply (ne_of_lt (step S T i l ?_)) same.symm
    intro k hk
    exact lt_of_le_of_ne (top k (mem_union_right _ hk)) (by
      intro e
      subst k
      exact (mem_sdiff.mp l).2 (mem_sdiff.mp hk).1)
  apply (ne_of_lt (step T S i r ?_)) same
  intro k hk
  exact lt_of_le_of_ne (top k (mem_union_left _ hk)) (by
    intro e
    subst k
    exact (mem_sdiff.mp r).2 (mem_sdiff.mp hk).1)

noncomputable def label (v : V) := (Fintype.equivFin V v).val
noncomputable def mark (v : V) : ℕ := 2^label v
noncomputable def toll (w : Walk (arcs G) x y n) :=
  ∑ i ∈ range n, (mark (w.atV i)+mark (w.atV (i+1)))

theorem mark_total (w : Walk (arcs G) x y n) :
    toll w + mark x + mark y = 2*∑ i ∈ range (n+1), mark (w.atV i) := by
  have r := sum_range_succ' (fun i => mark (w.atV i)) n
  have l := sum_range_succ (fun i => mark (w.atV i)) n
  rw [w.first] at r
  rw [w.last] at l
  unfold toll
  rw [sum_add_distrib]
  omega

theorem toll_rev (w : Walk (arcs G) x y n) (sy : Symm (arcs G)) :
    toll (w.rev sy) = toll w := by
  have h := mark_total (w.rev sy)
  have eq : (∑ i ∈ range (n+1), mark ((w.rev sy).atV i)) =
      ∑ i ∈ range (n+1), mark (w.atV i) := by
    simpa only [Walk.rev,Nat.add_sub_cancel] using
      sum_range_reflect (fun i => mark (w.atV i)) (n+1)
  rw [eq] at h
  have := mark_total w
  omega

theorem toll_join (w : Walk (arcs G) x y a) (v : Walk (arcs G) y z b) :
    toll (w.join v) = toll w + toll v := by
  have pre (i : ℕ) (hi : i ≤ a) : (w.join v).atV i = w.atV i := by
    rcases hi.eq_or_lt with rfl|lt
    · simp [Walk.join,w.last,v.first]
    simp [Walk.join,lt]
  have post (i : ℕ) : (w.join v).atV (a+i) = v.atV i := by simp [Walk.join]
  unfold toll
  rw [sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i h
    have := mem_range.mp h
    rw [pre i (by omega),pre (i+1) (by omega)]
  apply sum_congr rfl
  intro i _
  rw [post,Nat.add_assoc,post]

noncomputable def code (w : Walk (arcs G) x y n) := (range (n+1)).image (fun i => label (w.atV i))

theorem label_inj : Function.Injective (label (V := V)) :=
  fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h)

theorem code_sum (w : Walk (arcs G) x y n) (h : Short (arcs G) x y n) :
    ∑ i ∈ code w, (2:ℕ)^i = ∑ i ∈ range (n+1), mark (w.atV i) := by
  unfold code mark
  apply sum_image
  intro i hi j hj eq
  exact w.inj (Subset.refl _) h (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hj)) (label_inj eq)
end Better.Ties
