import LightEFTSpanners.CorrectedBinaryGuarantee

/-! Two executable jobs. The reference front has an exponential
enumeration charge, with one slot per subset and cut and one per forest
tuple. These slots do not price the internals of the search predicates.
The binary price applies to the remainder of the computation. -/
namespace LightEFTSpanners.Raw.Binary
open LightSpanners
variable {n : ℕ}

def two (P : Front n) (xs : List (Row n)) (f k s : ℕ) (eps : ℚ) : Job n :=
  job P xs (2*f) f 1 k s eps 0

def three (P : Front n) (xs : List (Row n)) (f k s : ℕ) (eps eta : ℚ) : Job n :=
  job P xs (2*f+extra eta f) f (extra eta f+1) k s eps eta

theorem two_verified {P : Front n} {time : List (Row n) → ℕ → ℕ} (hP : P.Contract time)
    (xs : List (Row n)) (hv : Valid xs) (f k s : ℕ) (eps : ℚ)
    (hf : 2≤f) (hk : 0<k) (heps : 0<eps) :
    Verified xs (2*f) f k s eps (2+256*(f:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k)))
      (time xs (2*f) + overhead xs f k s eps 0) (two P xs f k s eps) := by
  exact job_verified hP xs hv _ f 1 k s eps 0 le_rfl hf (by decide) hk heps _ (by simp)

theorem three_verified {P : Front n} {time : List (Row n) → ℕ → ℕ} (hP : P.Contract time)
    (xs : List (Row n)) (hv : Valid xs) (f k s : ℕ) (eps eta : ℚ)
    (hf : 2≤f) (hk : 0<k) (heps : 0<eps) (heta : 0<eta) :
    Verified xs ⌊(2+(eta:ℝ))*(f:ℝ)⌋₊ f k s eps
      (2+256*extremalLightness n ((1+(eps:ℝ))*(2*k))/(eta:ℝ))
      (time xs (2*f+extra eta f) + overhead xs f k s eps eta) (three P xs f k s eps eta) := by
  rw [← budget_eq heta]
  apply job_verified hP xs hv _ f (extra eta f+1) k s eps eta (by omega)
    hf (Nat.succ_pos _) hk heps
  rw [extra_eq]
  let L := extremalLightness n ((1+(eps:ℝ))*(2*k))
  have hL : 0 ≤ L := extremalLightness_nonneg n (threshold heps hk).2
  have hr : 0 < (eta:ℝ) := by exact_mod_cast heta
  have h := rounded_charging_le f hr (mul_nonneg (show (0:ℝ) ≤ 32 by norm_num) hL)
  have hm : 1+256*(f:ℝ)*L/(⌊(eta:ℝ)*(f:ℝ)⌋₊+1:ℕ) ≤ 1+256*L/(eta:ℝ) := by
    convert h using 1 <;> ring
  exact add_le_add_right (le_of_add_le_add_left hm) 2

def enumeration (xs : List (Row n)) (q : ℕ) : ℕ :=
  if n ≤ q+2 then 0 else 2^xs.length*(1+2^n) + 2^(xs.length*(q+1))

def exhaustive (n : ℕ) : Front n where
  seed xs q := (Reference.exactSeed xs q, 2^xs.length*(1+2^n))
  pack xs Z q := (Reference.pack xs Z q, 2^(xs.length*(q+1)))

theorem enumeration_eq (xs : List (Row n)) (q : ℕ) (hq : q+2 < n) :
    enumeration xs q =
      (xs.map Row.key).sublists.length *
        (1+(Finset.univ : Finset (Fin n)).powerset.card) +
      (Reference.packOptions xs q).length := by
  simp only [enumeration,ite_eq_right (not_le.mpr hq),List.length_sublists,
    List.length_map,Finset.card_powerset,Finset.card_univ,Fintype.card_fin,
    Reference.packOptions_length]

theorem exhaustive_contract (n : ℕ) : (exhaustive n).Contract enumeration := by
  intro xs hv q hq
  refine ⟨Reference.exact_seedOK hv q,Reference.pack_spec hv
    (Reference.exact_minimum hv q).2.1,Reference.pack_length xs _ q,?_⟩
  rw [enumeration,ite_eq_right (not_le.mpr hq)]
  exact le_rfl

theorem reference_two (xs : List (Row n)) (hv : Valid xs) (f k s : ℕ) (eps : ℚ)
    (hf : 2≤f) (hk : 0<k) (heps : 0<eps) :
    Verified xs (2*f) f k s eps (2+256*(f:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k)))
      (enumeration xs (2*f) + overhead xs f k s eps 0) (two (exhaustive n) xs f k s eps) :=
  two_verified (exhaustive_contract n) xs hv f k s eps hf hk heps

theorem reference_three (xs : List (Row n)) (hv : Valid xs) (f k s : ℕ) (eps eta : ℚ)
    (hf : 2≤f) (hk : 0<k) (heps : 0<eps) (heta : 0<eta) :
    Verified xs ⌊(2+(eta:ℝ))*(f:ℝ)⌋₊ f k s eps
      (2+256*extremalLightness n ((1+(eps:ℝ))*(2*k))/(eta:ℝ))
      (enumeration xs (2*f+extra eta f) + overhead xs f k s eps eta)
      (three (exhaustive n) xs f k s eps eta) :=
  three_verified (exhaustive_contract n) xs hv f k s eps eta hf hk heps heta

end LightEFTSpanners.Raw.Binary
