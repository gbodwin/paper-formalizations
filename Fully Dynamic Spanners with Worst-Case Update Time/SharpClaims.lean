import SharpExcess
namespace DynamicSpanners.Sharp
open Finset

/-- A dyadic family where even s = Δ and an integral residual cap fail.
The last inequality clears the denominator in Lemma 4.3. -/
theorem failure43 {C l : ℕ} (big : 128 ≤ l) (c : C ≤ L l) :
    let d := 2^(L l-3)
    let s := 4*d
    let G := halves s
    let n := Fintype.card (Side s)
    n = order l ∧ n.log2 = L l ∧ 1 ≤ d ∧ d < s ∧ s ≤ n ∧
    Simple G ∧ Degree G s ∧ (∃ u, (out G u).card = s) ∧
    (insertions G).Nodup ∧ (insertions G).toFinset = G ∧ (insertions G).length ≤ 4*n^2 ∧
    ∀ H R : Graph (Side s),
      (∀ u, (out R u).card*s ≤ s*d) →
      (∀ ⦃u v⦄, Adj G u v → Adj R u v ∨ Within H 5 u v) →
      C*s*n^2*n.log2^2 < H.card*s*d^2 := by
  intro d s G n
  have pos : 0 < d := Nat.pow_pos (by decide)
  have sp : 0 < s := by unfold s; omega
  have eq : n = order l := by rw [even_order big]; unfold n s; rw [order_size]; unfold d; omega
  have lg : n.log2 = L l := by rw [eq,order,Nat.log2_two_pow]
  have e : n = 8*d := eq.trans (even_order big)
  refine ⟨eq,lg,pos,by unfold s; omega,by unfold s; omega,halves_simple _,
    halves_degree _,exact_max sp,(inserted G).1,(inserted G).2.1,horizon _,?_⟩
  intro H R cap cover
  have deg : Degree R d := fun u =>
    Nat.le_of_mul_le_mul_right ((cap u).trans (Nat.mul_comm s d).le) sp
  have lower := single deg cover pos
  have short : 64*C*L l^2 < d := by
    have a := logarithms big c
    rw [← eq,e,Nat.mul_assoc 512] at a
    rw [Nat.mul_assoc 64]; omega
  rw [lg,e]
  calc
    _ = 64*C*L l^2*(s*d^2) := by ring
    _ < H.card*(s*d^2) := Nat.mul_lt_mul_of_pos_right (short.trans_le lower)
      (Nat.mul_pos sp (Nat.pow_pos pos))
    _ = _ := by ring

/-- Any legal oriented grouping with the indicated edge count is too large,
even when the partition depends on the sampled randomness. -/
theorem failure44 {V : Type*} [LinearOrder V] [Fintype V] {l C s d m : ℕ}
    (big : 128 ≤ l) (c : C ≤ L l) (ws : Rounds l (P l) s) (wd : Rounds l (Q l) d)
    (n : Fintype.card V = order l) (half : 2*m = order l)
    {gs : List (Graph V)} {H R : Graph V} (edges : (combine gs).card = m*m)
    (clean : Simple (combine gs)) (pack : Packed s gs) (t : gs.length*s ≤ 2*m)
    (inside : Inside 5 gs H R) (cap : Degree R (gs.length*d)) :
    C^3 * order l^4 * L l^2 * l^3 < H.card^3 := by
  obtain ⟨bound,small⟩ := balance big ws wd
  have load := dense (n.trans half.symm) edges clean pack inside cap t small
  rw [half] at load
  exact exceeds big c bound load

/-- Actual top-level emission on a prefix of valid insertions from empty.
The output can deduplicate, reverse orientation, and add all deeper layers. -/
theorem reached44 {l C s d : ℕ} (big : 128 ≤ l) (c : C ≤ L l)
    (ws : Rounds l (P l) s) (wd : Rounds l (Q l) d) :
    let m := 4 * 2^(L l-3)
    let t := (m+s-1)/s
    let gs := firstFit m t s
    let G := halves m
    Fintype.card (Side m) = order l ∧ (insertions G).Nodup ∧
    (insertions G).length ≤ 4*(order l)^2 ∧ (∃ u, (out G u).card = m) ∧
    Packed s gs ∧ gs.length = t ∧ combine gs = G ∧
    ∀ (S : Finset (Side m)) (H : Graph (Side m)),
      (∀ g ∈ gs, Hits g S d) → Sub (emitAll .five S gs) H →
      C^3 * order l^4 * L l^2 * l^3 < H.card^3 := by
  intro m t gs G
  have mpos : 0 < m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have half : 2*m = order l := by rw [even_order big]; unfold m; omega
  have n := (order_size m).trans half
  have sw := width_small big (balance big ws wd).1
  obtain ⟨room,cl⟩ := count ws.1 (show s ≤ m by omega)
  obtain ⟨pack,len,eq⟩ := reached room
  refine ⟨n,(inserted G).1,by rw [←n]; exact horizon _,exact_max mpos,pack,len,eq,?_⟩
  intro S H hit keep
  obtain ⟨inside,deg⟩ := actual .five S d hit keep
  have cg : combine gs = halves m := eq
  apply failure44 big c ws wd n half _ _ pack _ inside deg
  · rw [cg,halves_size]
  · rw [cg]; exact halves_simple _
  · rw [show gs.length = t from len]; exact cl

end DynamicSpanners.Sharp
