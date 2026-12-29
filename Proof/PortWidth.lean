import PortEncoding
namespace LightEFTSpanners.NativeWeighted.Layers.Ports
open Finset Raw Raw.Binary SimpleGraph
open scoped NNReal
variable {n m N q b : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)} {A : Ids m}
variable {w : Fin m → ℝ≥0} {d : Rows n m}

theorem inverse_bits (x : ℕ) :
    Fits (x+1) (((x:ℚ)+1)⁻¹) := by
  have h : x+1 < 2^(x+1) := Nat.lt_pow_self (by decide)
  rw [← Nat.cast_add_one]
  unfold Fits
  rw [Rat.num_inv,Rat.den_inv]
  have hx : 0 < x+1 := by omega
  generalize x+1 = y at *
  have hy : (0:ℤ) < y := by exact_mod_cast hx
  simp [hx.ne',Int.sign_eq_one_of_pos hy,h]

theorem price_bits (p : Ports n m N) (ha : A.Nonempty) (hd : Represents d G w A b) (k : Key N) :
    Fits (b+(N*N+1)) (p.price d A k) := by
  unfold price
  dsimp only
  split
  · rename_i h
    obtain ⟨e,he,hc⟩ := mem_image.mp (min'_mem _ h)
    rw [← hc]
    exact (hd.bits _ (mem_filter.mp he).1).widen (by omega)
  · obtain ⟨e,he,hl,_⟩ := low_attained d ha
    rw [div_eq_mul_inv,hl,← Nat.cast_mul]
    exact (hd.bits _ he).mul (inverse_bits _)

theorem bits_le {x : ℚ} (hx : Fits b x) (hb : 0 < b) : rationalBits x ≤ b := by
  have h (a : ℕ) (ha : a < 2^b) : digits a ≤ b := by
    by_cases hz : a = 0
    · subst a;exact hb
    · exact (Nat.log2_lt hz).mpr ha
  exact max_le (h _ hx.1) (h _ hx.2)

theorem row_bound {xs : List (Row N)} (hb : 0 < b)
    (h : ∀ r ∈ xs, digits r.id ≤ b ∧ Fits b r.weight) : rowBits xs ≤ b := by
  induction xs with
  | nil => exact hb
  | cons a l ih =>
    have hh := h a List.mem_cons_self
    exact max_le (max_le hh.1 (bits_le hh.2 hb)) (ih (fun e he => h e (List.mem_cons_of_mem _ he)))

theorem width_bound (h : Layout p G A q) (ha : A.Nonempty) (hd : Represents d G w A b)
    (hp : ∀ e ∈ A, 0 < d.cost e) :
    size (p.records d A) q 1 0 1 0 ≤
      N + N*N + (b+(N*N+1)+q+digits 1+rationalBits 1+rationalBits 0+1)+1 := by
  have hl := (encode_spec h ha hd hp).2.2.2
  have hh : rowBits (p.records d A) ≤ b+(N*N+1) := by
    apply row_bound (by omega)
    intro r hr
    unfold records write at hr
    obtain ⟨⟨k,i⟩,hi,rfl⟩ := List.mem_map.mp hr
    have hl' := (List.mem_zipIdx hi).2.1
    unfold records write at hl
    rw [List.length_map,List.length_zipIdx] at hl
    exact ⟨show digits i ≤ _ by unfold digits;have := Nat.log2_le_self i; omega,
      price_bits p ha hd k⟩
  have hq : digits q ≤ q+1 := Nat.succ_le_succ (Nat.log2_le_self _)
  unfold size inputBits
  omega
end LightEFTSpanners.NativeWeighted.Layers.Ports
