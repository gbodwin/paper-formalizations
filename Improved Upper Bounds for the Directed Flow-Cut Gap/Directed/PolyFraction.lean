import Directed.PolyExact
namespace Directed.Poly
open Finset Height
open scoped Classical
variable {I J : Type} [Fintype J] {n b : ℕ} {x : J → ℚ}

def UnitEntry (x : ℚ) := x = 0 ∨ x = 1 ∨ x = -1

def hom (x : J → ℚ) (j : Option J) : ℚ := j.elim 1 x
def row (a : J → ℚ) (r : ℚ) (j : Option J) : ℚ :=
  j.elim (-(r.num:ℚ)) (fun i => (r.den:ℚ)*a i)

theorem row_dot (a : J → ℚ) (r : ℚ) (z : Option J → ℚ) :
    dot (row a r) z = (r.den:ℚ)*(dot a (fun j => z (some j)) - r*z none) := by
  unfold dot
  rw [Fintype.sum_option]
  simp only [row,Option.elim,mul_assoc,← mul_sum]
  rw [← Rat.mul_den_eq_num]
  ring

omit [Fintype J] in
theorem row_bound {a : J → ℚ} {r : ℚ} (h : ∀ j, UnitEntry (a j)) (u : Small b r)
    (j : Option J) : Coeff b (row a r j) := by
  have d : (r.den:ℚ) ≤ ((2^b:ℕ):ℚ) := by exact_mod_cast u.2
  have p : |(r.num:ℚ)| ≤ ((2^b:ℕ):ℚ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast u.1
  cases j with
  | none =>
    change Coeff b (-(r.num:ℚ))
    exact ⟨⟨-r.num,by simp⟩,by rw [abs_neg]; exact p⟩
  | some i =>
    change Coeff b ((r.den:ℚ)*a i)
    rcases h i with e|e|e
    · rw [e,mul_zero]
      exact ⟨⟨0,by simp⟩,by simp⟩
    · rw [e,mul_one]
      exact ⟨⟨r.den,by simp⟩,by simpa using d⟩
    rw [e,mul_neg_one]
    exact ⟨⟨-(r.den:ℤ),by simp⟩,by simpa using d⟩

theorem hom_size (hs : (supp x).card ≤ n) : (supp (hom x)).card ≤ n+1 := by
  have sub : supp (hom x) ⊆ insert none ((supp x).image some) := by
    rintro (_|j) h
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_image_of_mem some
      (show j ∈ supp x from mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩))
  exact (card_le_card sub).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_image_le.trans hs) _))

def Compact (m : ℕ) (x : J → ℚ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ 2^m ∧ ∀ j, ∃ a : ℕ, a ≤ 2^m ∧ x j = (a:ℚ)/d

theorem compact_vertex {A : I → J → ℚ} {r : I → ℚ} (h : rigid A r x)
    (hx : ∀ j, 0 ≤ x j) (hs : (supp x).card ≤ n)
    (ha : ∀ i j, UnitEntry (A i j)) (hr : ∀ i, Small b (r i)) :
    Compact (radius (n+1) b) x := by
  have pos : 0 < hom x none := zero_lt_one
  have nn : ∀ j, 0 ≤ hom x j := by rintro (_|j); exact pos.le; exact hx j
  obtain ⟨z,lim,ne,hz,fix⟩ := small_ray (hom_size hs) nn ⟨none,pos⟩ b
  let v (j : J) : ℚ := z (some j)
  let t : ℚ := z none
  have fixed : fixedOn A r x (shift v x (-t)) := by
    intro i hi
    have e := fix (row (A i) (r i)) (row_bound (ha i) (hr i)) (by
      rw [row_dot]
      change ((r i).den:ℚ)*(dot (A i) x - r i*1) = 0
      rw [hi,mul_one,sub_self,mul_zero])
    rw [row_dot] at e
    have dn : ((r i).den:ℚ) ≠ 0 := by exact_mod_cast (r i).den_pos.ne'
    have q : dot (A i) v - r i*t = 0 := (mul_eq_zero.mp e).resolve_left dn
    rw [dot_shift,hi]; linarith only [q]
  have zero (j : J) (e : x j = 0) : shift v x (-t) j = 0 := by
    simp [shift,v,hz (some j) e,e]
  have prop (j : J) : (z (some j):ℚ) = x j * (z none:ℚ) := by
    have a := h _ zero fixed j
    unfold shift v t at a
    linarith only [a]
  have dp : 0 < z none := by
    by_contra! m
    have eq := Nat.eq_zero_of_le_zero m
    obtain ⟨(_|j),e⟩ := ne
    · exact e eq
    have a := prop j
    simp [eq] at a
    exact e a
  exact ⟨z none,dp,lim _,fun j => ⟨z (some j),lim _,
    (eq_div_iff (by positivity)).mpr (prop j).symm⟩⟩
end Directed.Poly
