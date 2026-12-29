import ReachabilityPreservers.Grid

namespace ReachabilityPreservers.Parabola
open Finset

theorem dense {n p s : ℕ} (hn : 2 ≤ n) (sn : s ≤ n) (cap : p ≤ s*n) :
    ∃ m, Lower n p s m ∧ p ≤ 9*m := by
  let a := min s (n/2)
  let b := n/2
  let S := family 1 1 a
  let T := (range b).image (fun i => (1,0,i) : ℕ → Point)
  have sa : S.card = a := by simp [S,family_size]
  have tb : T.card = b := by
    unfold T
    rw [card_image_of_injective _ (by intro x y h; simpa using h),card_range]
  let m := min p (a*b)
  have le : m ≤ (S ×ˢ T).card := by rw [card_product,sa,tb]; exact min_le_right _ _
  obtain ⟨E,e,eq⟩ := exists_subset_card_eq le
  have u : (S ∪ T).card ≤ n := (card_union_le _ _).trans (by rw [sa,tb]; unfold a b; omega)
  refine ⟨m,pad (G := E) (P := E) u subset_union_left (sa.le.trans (min_le_left _ _)) sn
    (e.trans (product_subset_product subset_union_left subset_union_right))
    (e.trans (product_subset_product (by rfl) subset_union_right))
    (eq.le.trans (min_le_left _ _)) cap ?_,?_⟩
  · intro H h
    rw [← eq]
    apply card_le_card
    intro z hz
    have x (v) (hv : v ∈ S) : v.1 = 0 := by have := (family_mem.mp hv).1; omega
    have y (v) (hv : v ∈ T) : v.1 = 1 := by obtain ⟨i,_,rfl⟩ := mem_image.mp hv; rfl
    obtain ⟨s1,t1⟩ := mem_product.mp (e hz)
    have r := h.2 z hz (.single hz)
    rcases r.cases_head with a1|⟨w,hw,wr⟩
    · have a2 := x _ s1
      rw [a1,y _ t1] at a2
      contradiction
    rcases wr.cases_head with rfl'|⟨v,hv,_⟩
    · rw [rfl'] at hw
      exact hw
    · have h1 := y _ (mem_product.mp (e (h.1 hw))).2
      have h2 := x _ (mem_product.mp (e (h.1 hv))).1
      change w.1 = 1 at h1
      change w.1 = 0 at h2
      omega
  · have s3 : s ≤ 3*a := by unfold a; omega
    have n3 : n ≤ 3*b := by unfold b; omega
    have ab : s*n ≤ 9*(a*b) := by nlinarith [Nat.mul_le_mul s3 n3]
    unfold m
    omega

def node (j : ℕ) : Point := (0,0,j)
def chain (n : ℕ) := (range n).image fun i => (node i,node (i+1))

theorem chain_reach (n : ℕ) : Reach (chain n) (node 0) (node n) := by
  suffices ∀ j, j ≤ n → Reach (chain n) (node 0) (node j) from this n le_rfl
  intro j
  induction j with
  | zero => exact fun _ => .refl
  | succ j ih =>
    exact fun h => (ih (by omega)).tail (mem_image.mpr ⟨j,mem_range.mpr h,rfl⟩)

theorem chain_cut {n : ℕ} {H : Graph Point} (sub : H ⊆ chain n)
    {v : Point} (h : Reach H (node 0) v) :
    ∀ i < v.2.2, (node i,node (i+1)) ∈ H := by
  induction h with
  | refl => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | tail _ he ih =>
    obtain ⟨j,_,eq⟩ := mem_image.mp (sub he)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact ih i lt
    · exact he

theorem sparse {n p s : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p) (hs : 1 ≤ s) (sn : s ≤ n)
    (cap : p ≤ s*n) : Lower n p s (n-1) := by
  let U := (range n).image node
  let d := n-1
  have u (i) (hi : i ≤ d) : node i ∈ U := mem_image.mpr ⟨i,mem_range.mpr (by unfold d at hi; omega),rfl⟩
  have un : U.card ≤ n := card_image_le.trans (card_range _).le
  refine pad (G := chain d) (P := {(node 0,node d)}) (S := {node 0}) un
    (singleton_subset_iff.mpr (u _ (Nat.zero_le _))) (by simpa using hs) sn ?_
    (singleton_subset_iff.mpr (mem_product.mpr ⟨mem_singleton_self _,u d le_rfl⟩))
    (by simpa using hp) cap ?_
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have lt := mem_range.mp hi
    exact mem_product.mpr ⟨u i lt.le,u _ lt⟩
  · intro H h
    have r := h.2 _ (mem_singleton_self _) (chain_reach d)
    have c := chain_cut h.1 r
    change d ≤ H.card
    rw [← card_range d]
    exact card_le_card_of_injOn (fun i => (node i,node (i+1)))
      (fun i hi => c i (mem_range.mp hi)) (by intro i _ j _ e; simp [node] at e; omega)

end ReachabilityPreservers.Parabola
