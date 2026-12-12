import LightEFTSpanners.CorrectedEndToEndRuntime
import Mathlib.Algebra.BigOperators.Fin

/-! Bit representation of the random source. The i-th bit of a
word has place value 2^i. A word read has the value of these bits,
and every address is distinct. Supply the whole tape, even on paths
that will report exhaustion. -/
namespace LightEFTSpanners.Fair
open FiniteProbability Finset

abbrev Bits (b : ℕ) := Fin b → Fin 2
def asWord (b : ℕ) : Decoder (Bits b) (Word b) :=
  ⟨fun _ => true,finFunctionFinEquiv⟩

theorem asWord_val (b : ℕ) (x : Bits b) :
    ((asWord b).value x).val = ∑ i, (x i).val * 2^i.val := finFunctionFinEquiv_apply x

noncomputable def bitLaw : Law (Fin 2) where
  mass _ := 1/2
  nonneg _ := by norm_num
  total := by simp

theorem bit_word (b : ℕ) : Simulates (asWord b) (productLaw bitLaw) (words b) 1 := by
  intro y
  let e : Bits b ≃ Word b := finFunctionFinEquiv
  unfold Law.prob
  rw [sum_eq_single (e.symm y)]
  · have he : (asWord b).value (e.symm y) = y := e.apply_symm_apply y
    rw [ite_eq_left ⟨rfl,he⟩]
    simp [productLaw,bitLaw,words]
  · intro x _ hx
    apply ite_eq_right
    exact fun hh => hx (e.eq_symm_apply.mpr hh.2)
  · simp

set_option synthInstance.maxSize 4096

abbrev TapeBits (V J : Type) (m b d : ℕ) := Fin d → J → Fin m → Sym2 V → Bits b

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

noncomputable def bitsLaw (V J : Type) [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
    (m b d : ℕ) : Law (TapeBits V J m b d) :=
  productLaw (productLaw (productLaw (productLaw (productLaw bitLaw))))

def readWords (V J : Type) [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
    (m b d : ℕ) : Decoder (TapeBits V J m b d) (TapeWords V J m b d) :=
  ((((asWord b).batch (Sym2 V)).batch (Fin m)).batch J).batch (Fin d)

theorem bits_ok (m b d : ℕ) (x : TapeBits V J m b d) :
    (readWords V J m b d).ok x = true := by
  simp [readWords,Decoder.batch,asWord]

theorem bits_law (m b d : ℕ) :
    Simulates (readWords V J m b d) (bitsLaw V J m b d) (tapeLaw V J m b d) 1 := by
  have h := ((((bit_word b).batch (J:=Sym2 V)).batch (J:=Fin m)).batch (J:=J)).batch (J:=Fin d)
  simp only [one_pow] at h
  exact h

theorem bits_event (m b d : ℕ) (P : TapeWords V J m b d → Prop) :
    (bitsLaw V J m b d).prob (fun x => P ((readWords V J m b d).value x)) =
      (tapeLaw V J m b d).prob P := by
  simpa only [bits_ok,true_and,one_mul] using (bits_law m b d).event P

abbrev Address (V J : Type) (m b d : ℕ) := Fin d × J × Fin m × Sym2 V × Fin b

omit [DecidableEq J] in
theorem address_count (m b d : ℕ) : Fintype.card (Address V J m b d) = cells V J m d*b := by
  simp only [Address,Fintype.card_prod,Fintype.card_fin,cells]
  ring

end LightEFTSpanners.Fair
