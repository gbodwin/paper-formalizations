import SharpGroups
namespace DynamicSpanners.Sharp
open Finset Example
abbrev Side (m : ℕ) := Vertex m 1 m
def halves (m : ℕ) : Graph (Side m) := left m 1 m ×ˢ (univ \ left m 1 m)

theorem order_size (m : ℕ) : Fintype.card (Side m) = 2*m := by
  rw [Fintype.card_fin,Nat.one_mul,Nat.two_mul]

theorem halves_size (m : ℕ) : (halves m).card = m*m := by
  unfold halves
  rw [card_product,left_count,card_sdiff_of_subset (subset_univ _),card_univ,left_count,order_size]
  rw [show 2*m-m=m by omega]

theorem halves_simple (m : ℕ) : Simple (halves m) := by
  intro u v x y
  exact (mem_sdiff.mp (mem_product.mp x).2).2 (mem_product.mp y).1

theorem halves_degree (m : ℕ) : Degree (halves m) m := by
  intro u
  have sub : out (halves m) u ⊆ (univ \ left m 1 m) :=
    fun _ h => (mem_product.mp (mem_filter.mp h).2).2
  apply (card_le_card sub).trans
  rw [card_sdiff_of_subset (subset_univ _),card_univ,left_count,order_size]
  omega

theorem exact_max {m : ℕ} (pos : 0 < m) :
    ∃ u, (out (halves m) u).card = m := by
  obtain ⟨u,h⟩ := card_pos.mp (show 0 < (left m 1 m).card by rw [left_count]; exact pos)
  have eq : out (halves m) u = univ \ left m 1 m := by ext; simp [out,halves,h]
  refine ⟨u,?_⟩
  rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,left_count,order_size]
  omega

def insertions {V : Type*} [LinearOrder V] (G : Graph V) :=
  (G.image (toLex : V × V → V ×ₗ V)).sort.map ofLex

theorem inserted {V : Type*} [LinearOrder V] (G : Graph V) :
    (insertions G).Nodup ∧ (insertions G).toFinset = G ∧ (insertions G).length = G.card := by
  have nd : (insertions G).Nodup := List.Nodup.map (fun _ _ h => congrArg toLex h)
    (sort_nodup _ _)
  have eq : (insertions G).toFinset = G := by ext ⟨u,v⟩; simp [insertions]
  exact ⟨nd,eq,(List.toFinset_card_of_nodup nd).symm.trans (congrArg Finset.card eq)⟩

theorem horizon (m : ℕ) : (insertions (halves m)).length ≤ 4*(Fintype.card (Side m))^2 := by
  rw [(inserted _).2.2,halves_size,order_size,Nat.mul_pow,Nat.pow_two m]
  omega

def firstFit (m t s : ℕ) := adds s (List.replicate t ∅) (insertions (halves m))

theorem reached {m t s : ℕ} (room : m ≤ t*s) :
    Packed s (firstFit m t s) ∧ (firstFit m t s).length = t ∧
    combine (firstFit m t s) = halves m := by
  let gs := List.replicate t (∅ : Graph (Side m))
  let layer := Plan.layer s t 1 (.base 1)
  have init := Plan.initial (V:=Side m) layer
  have pack : Packed s gs := init.1.1
  have empty : combine gs = ∅ := init.2
  have len : gs.length = t := List.length_replicate ..
  have xs := inserted (halves m)
  have h : combine gs ∪ (insertions (halves m)).toFinset = halves m := by
    rw [empty,xs.2.1,empty_union]
  obtain ⟨p,l,c,_⟩ := adds_spec _ pack xs.1 (by simp [empty])
    (by rw [h,len]; exact fun u => (halves_degree m u).trans room) 0
  exact ⟨p,l.trans len,c.trans h⟩

/-- The single-group obstruction at a legal width equal to the actual degree. -/
theorem single {d k : ℕ} {H R : Graph (Side (4*d))}
    (cap : Degree R d)
    (cover : ∀ ⦃u v⦄, Adj (halves (4*d)) u v → Adj R u v ∨ Within H k u v)
    (pos : 0 < d) : d ≤ H.card := by
  have a := one (halves_simple _) (halves_degree _) cap cover
  rw [halves_size,order_size] at a
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*d by omega)
  rw [show 4*d*(4*d)=8*d*d+8*d*d by ring,show 2*(4*d)=8*d by ring] at a
  exact Nat.le_of_add_le_add_left a

/-- This bound needs only the edge count and the top layer's service
condition. The orientation and the actual width-respecting partition are free. -/
theorem dense {V : Type*} [LinearOrder V] [Fintype V] {m s d k : ℕ}
    {gs : List (Graph V)} {H R : Graph V}
    (n : Fintype.card V = 2*m) (edges : (combine gs).card = m*m)
    (clean : Simple (combine gs)) (pack : Packed s gs)
    (inside : Inside k gs H R) (cap : Degree R (gs.length*d))
    (count : gs.length*s ≤ 2*m) (small : 8*d ≤ s) :
    (2*m)^2 ≤ 16*s*H.card := by
  have h := capacity clean pack inside cap
  rw [edges,n] at h
  have a : 8*(gs.length*d) ≤ 2*m := by
    rw [show 8*(gs.length*d) = gs.length*(8*d) by ring]
    exact (Nat.mul_le_mul_left _ small).trans count
  have q : 2*(2*m*(gs.length*d)) ≤ m*m := by
    have b := Nat.mul_le_mul_left m (show 2*(2*(gs.length*d)) ≤ m by omega)
    simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using b
  rw [show (2*m)^2 = 4*(m*m) by ring,show 16*s*H.card = 8*(2*s*H.card) by ring]
  omega
end DynamicSpanners.Sharp
