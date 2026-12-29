import Price
namespace LightEFTSpanners.NativeWeighted.Layers.Exact
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m N q b f : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)}
variable {w : Fin m → ℝ≥0} {A H B : Ids m} {d : Rows n m} {T : Fin (q+1) → Ids m}

theorem tiny_width (N b m : ℕ) : Fits (b+(N*N+1)+b*m+2) (tiny N b m) := by
  have hp : 0 < 2^exponent N b m := by positivity
  have hi : (0:ℤ) < (↑(2^exponent N b m:ℕ):ℤ) := by exact_mod_cast hp
  have hl : 2^exponent N b m < 2^(b+(N*N+1)+b*m+2) :=
    Nat.pow_lt_pow_right (by decide) (by unfold exponent;omega)
  have h1 : 1 < 2^(b+(N*N+1)+b*m+2) := by omega
  unfold Fits tiny
  rw [Rat.num_inv,Rat.den_inv]
  generalize 2^exponent N b m = y at *
  simp [hp.ne',Int.sign_eq_one_of_pos hi,h1,hl]

theorem fits_price (p : Ports n m N) (hd : Represents d G w A b) (k : Key N) :
    Fits (b+(N*N+1)+b*m+2) (price p d A b k) := by
  unfold price
  rw [(Tariff.lookup_spec _ _).1]
  unfold Tariff.answer
  split
  · rename_i h
    obtain ⟨e,he,hc⟩ := mem_image.mp (min'_mem _ h)
    rw [← hc]
    exact (hd.bits _ (mem_filter.mp he).1).widen (by omega)
  · exact tiny_width _ _ _

theorem width_bound (h : Ports.Layout p G A q) (hd : Represents d G w A b)
    (hp : ∀ e ∈ A, 0 < d.cost e) :
    size (records p d A b) q 1 0 1 0 ≤
      N + N*N + (b+(N*N+1)+b*m+2+q+digits 1+rationalBits 1+rationalBits 0+1)+1 := by
  have hl := (encode_spec h hd hp).2.2.2.2
  have hh : rowBits (records p d A b) ≤ b+(N*N+1)+b*m+2 := by
    apply Ports.row_bound (by omega)
    intro r hr
    unfold records write at hr
    obtain ⟨⟨k,i⟩,hi,rfl⟩ := List.mem_map.mp hr
    have hl' := (List.mem_zipIdx hi).2.1
    unfold records write at hl
    rw [List.length_map,List.length_zipIdx] at hl
    exact ⟨show digits i ≤ _ by unfold digits;have := Nat.log2_le_self i; omega,
      fits_price p hd k⟩
  have hq : digits q ≤ q+1 := Nat.succ_le_succ (Nat.log2_le_self _)
  unfold size inputBits
  omega
end LightEFTSpanners.NativeWeighted.Layers.Exact
