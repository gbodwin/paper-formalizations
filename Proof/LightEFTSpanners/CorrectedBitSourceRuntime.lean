import LightEFTSpanners.CorrectedIndependentBits

/-! Equivalent bit-addressed semantics of the random input. The
packing function specifies the value of a binary word at an address;
its bits are already in little-endian order on the input tape. -/
namespace LightEFTSpanners.Raw.Binary
open Fair FiniteProbability LightSpanners CorrectedRuntime
set_option synthInstance.maxSize 4096

variable {n q f k s t : ℕ} {xs : List (Row n)} {eps : ℚ} {L : ℝ}

abbrev Job.BitSource (A : Job n) := TapeBits (Fin n) A.J A.m A.w A.d

def Job.wordView (A : Job n) (x : A.BitSource) : A.Source :=
  fun i j u e => (asWord A.w).value (x i j u e)

theorem Job.wordValue (A : Job n) (x : A.BitSource) (i j u e) :
    (A.wordView x i j u e).val = ∑ b : Fin A.w, (x i j u e b).val * 2^b.val :=
  asWord_val _ _

def Job.addressCount (A : Job n) :=
  let _ := A.fi
  Fintype.card (Address (Fin n) A.J A.m A.w A.d)

theorem Job.addressCount_eq (A : Job n) : A.addressCount = A.bits := by
  let _ := A.fi
  exact address_count _ _ _

noncomputable def Job.bitFailure (A : Job n) (P : List (Row n) → Prop) :=
  let _ := A.fi
  let _ := A.de
  (bitsLaw (Fin n) A.J A.m A.w A.d).prob
    (fun x => ¬ ∃ ys, A.output (A.wordView x) = some ys ∧ P ys)

theorem Job.bitFailure_eq (A : Job n) (P : List (Row n) → Prop) :
    A.bitFailure P = A.failure P := by
  let _ := A.fi
  let _ := A.de
  unfold bitFailure failure
  dsimp only
  simp only [Job.output_iff,not_and_or]
  exact bits_event A.m A.w A.d (fun x =>
    (A.run x).accepted ≠ true ∨ ¬ P (A.run x).rows)

def BitVerified (xs : List (Row n)) (q f k s : ℕ) (eps : ℚ) (L : ℝ)
    (time : ℕ) (A : Job n) : Prop :=
  introStretch eps k ≤ (1+2*eps)*(2*k-1) ∧
  A.addressCount ≤ bitBound n xs.length s ∧
  (∀ x : A.BitSource, (A.run (A.wordView x)).work ≤ time) ∧
  ∃ R, IsMinimumFTPreserver (graph xs) R (realWeight xs) q ∧
    A.bitFailure (Outcome xs R f k eps L) ≤ ((n:ℝ)^s)⁻¹

theorem Verified.bits {A : Job n} (h : Verified xs q f k s eps L t A) :
    BitVerified xs q f k s eps L t A := by
  obtain ⟨ht,hb,hc,R,hr,hp⟩ := h
  exact ⟨ht,by rw [Job.addressCount_eq]; exact hb,fun x => hc (A.wordView x),
    R,hr,by rw [Job.bitFailure_eq]; exact hp⟩

theorem end_to_end_bits :
    ∃ p : Polynomial ℕ, ∀ n (xs : List (Row n)), Valid xs →
      ∀ (f k s : ℕ) (eps : ℚ), 2 ≤ f → 0 < k → 0 < eps →
        BitVerified xs (2*f) f k s eps
          (2+256*(f:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k)))
          (p.eval (size xs f k s eps 0)) (algorithmTwo xs f k s eps) ∧
        ∀ eta : ℚ, 0 < eta →
          BitVerified xs ⌊(2+(eta:ℝ))*(f:ℝ)⌋₊ f k s eps
            (2+256*extremalLightness n ((1+(eps:ℝ))*(2*k))/(eta:ℝ))
            (p.eval (size xs f k s eps eta)) (algorithmThree xs f k s eps eta) := by
  obtain ⟨p,hp⟩ := end_to_end
  refine ⟨p,?_⟩
  intro n xs hv f k s eps hf hk he
  obtain ⟨h₂,h₃⟩ := hp n xs hv f k s eps hf hk he
  exact ⟨h₂.bits,fun eta heta => (h₃ eta heta).bits⟩

end LightEFTSpanners.Raw.Binary
