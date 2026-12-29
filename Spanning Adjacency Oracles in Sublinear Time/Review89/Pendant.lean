import Review89.Sampling
import Review87.Trees

/-! PDF p. 18. Clique with a single pendant vertex, at arbitrarily
large square orders. Neither the probability scale nor the asserted
lower estimate is valid, even up to absolute constant factors. -/
namespace Spanning.Review89.Pendant
open Finset Color
variable {n : ℕ}

def graph (n : ℕ) : Graph (Vertex n) :=
  univ.filter fun e => e.1 < e.2 ∧ (e.1.val ≠ 0 ∨ e.2.val = 1)

theorem simple (n : ℕ) : Simple (graph n) := fun _ h => (mem_filter.mp h).2.1

theorem leaf (a b : Vertex n) (z : a.val = 0) (o : b.val = 1) :
    deg (graph n) a = 1 := by
  have eq : (univ.filter fun w => Link (graph n) a w) = {b} := by
    ext w
    simp only [mem_filter,mem_univ,true_and,Link,graph,mem_singleton]
    constructor
    · rintro (⟨_,h⟩|⟨h,_⟩)
      · exact Fin.ext ((h.resolve_left (not_not.mpr z)).trans o.symm)
      · change w.val < a.val at h
        omega
    · intro hw
      subst w
      exact .inl ⟨show a.val < b.val by omega,.inr o⟩
  unfold deg
  rw [eq,card_singleton]

theorem clique (a v : Vertex n) (z : a.val = 0) (ne : v ≠ a) :
    n-2 ≤ deg (graph n) v := by
  have sub : ((univ : Finset (Vertex n)).erase a).erase v ⊆
      univ.filter fun w => Link (graph n) v w := by
    intro w h
    obtain ⟨wv,m⟩ := mem_erase.mp h
    have wa := (mem_erase.mp m).1
    have p : v.val ≠ 0 := fun e => ne (Fin.ext (e.trans z.symm))
    have q : w.val ≠ 0 := fun e => wa (Fin.ext (e.trans z.symm))
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases lt_or_gt_of_ne wv with l|l
    · exact .inr (mem_filter.mpr ⟨mem_univ _,l,.inl q⟩)
    · exact .inl (mem_filter.mpr ⟨mem_univ _,l,.inl p⟩)
  have k := card_le_card sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at k
  exact k

theorem dense (hn : 6 ≤ n) :
    (∃ v, deg (graph n) v = 1) ∧ (∀ v, 1 ≤ deg (graph n) v) ∧
    n*n ≤ 2*Scan.volume (graph n) := by
  let a : Vertex n := ⟨0,by omega⟩
  let b : Vertex n := ⟨1,by omega⟩
  have la := leaf a b rfl rfl
  refine ⟨⟨a,la⟩,?_,?_⟩
  · intro v
    by_cases e : v = a
    · exact e.symm ▸ la.ge
    · exact le_trans (by omega : 1 ≤ n-2) (clique a v rfl e)
  · have h := sum_le_sum (s:=univ.erase a)
      (fun v hv => clique a v rfl (mem_erase.mp hv).1)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
    unfold Scan.volume
    rw [← add_sum_erase _ _ (mem_univ a),la]
    have z : (n-1)*(n-2) + 3*n = n*n+2 := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hn
      simp only [show 6+u-1=5+u by omega,show 6+u-2=4+u by omega]
      ring
    nlinarith

/-- R can be arbitrarily large. With n=R², δ=1 and nD=volume,
D/R exceeds any prescribed t, whereas t times even the entire graph
is smaller than n^(3/2) D/δ = R*volume. -/
theorem obstruction (t R : ℕ) (large : 2*t+3 ≤ R) :
    let n := R^2
    ∃ I : Input n, (∃ v, deg I.graph v = 1) ∧ (∀ v, 1 ≤ deg I.graph v) ∧
      t*n*R < Scan.volume I.graph ∧
      ∀ H ⊆ I.graph, t*H.card < R*Scan.volume I.graph := by
  intro n
  have hn : 6 ≤ n := by unfold n; nlinarith
  obtain ⟨a,b,d⟩ := dense hn
  let I := Review87.Trees.rowOrder (graph n) (simple n)
  have pos : 0 < n := by omega
  have r : 2*t*R < n := by unfold n; nlinarith
  have small : t*n*R < Scan.volume (graph n) := by
    linarith only [d,Nat.mul_lt_mul_of_pos_left r pos]
  refine ⟨I,a,b,small,?_⟩
  intro H sub
  have v : 0 < Scan.volume I.graph := Nat.zero_lt_of_lt small
  rw [Scan.average_input] at v ⊢
  apply lt_of_le_of_lt (Nat.mul_le_mul_left t (card_le_card sub))
  rw [← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

end Spanning.Review89.Pendant
