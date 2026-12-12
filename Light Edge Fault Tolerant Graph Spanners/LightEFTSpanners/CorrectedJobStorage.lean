import LightEFTSpanners.CorrectedBitSourceRuntime
import LightEFTSpanners.CorrectedRegisterTrace

/-! Explicit widths at the entry points. The large-budget branch
makes the saturation comparison without allocating q forest slots. -/
namespace LightEFTSpanners.Raw.Binary
open CorrectedRuntime RationalDistance Hosts
variable {n b f k q s : ℕ} {eps eta : ℚ} {xs : List (Row n)}

theorem floor_fit {x : ℚ} (hx : Fits b x) : ⌊x⌋₊ < 2^b := by
  refine lt_of_le_of_lt (Nat.floor_le_of_le ?_) hx.1
  rw [Rat.le_iff]
  simp only [Rat.den_natCast,Rat.num_natCast,Nat.cast_one,mul_one]
  have hi : x.num ≤ (x.num.natAbs : ℤ) := by omega
  exact hi.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast x.den_pos))

theorem budget_fit (hf : f < 2^b) (hb : 0 < b) (heta : Fits b eta) :
    2*f+extra eta f+2 < 2^width n b := by
  have he : extra eta f < 2^(b+b) := floor_fit (heta.mul (Fits.natCast hf hb))
  have h : f < 2^(b+b) := hf.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hw : 2^(b+b+2) ≤ 2^width n b :=
    Nat.pow_le_pow_right (by decide) (by unfold width; omega)
  rw [pow_add _ (b+b) 2] at hw
  norm_num at hw
  omega

def DistanceStorage (xs : List (Row n)) (k b : ℕ) (eps : ℚ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n),
    let w := weight xs
    Fits (width n b) (introStretch eps k*w s(u,v)) ∧
    (∀ i ≤ n, ∀ a : Fin n, entryFits (width n b) (tableWork G w v i).1[a.val]) ∧
    ∀ i < n, ∀ a d : Fin n, ∀ l : List (Fin n),
      entryFits (width n b) (candidate G w (tableWork G w v i).1 a d) ∧
      entryFits (width n b) (scanWork G w (tableWork G w v i).1 a l).1

theorem distance_storage (hv : Valid xs) (he : Encoded xs b) (hk : k < 2^b)
    (heps : Fits b eps) : DistanceStorage xs k b eps := by
  intro G inst u v w
  obtain ⟨ht,hv',hs⟩ := test_widths G hv he hk heps u v
  have h : distanceWidth b n ≤ width n b := by unfold width; omega
  refine ⟨ht.widen (by unfold width; omega),fun i hi a => (hv' i hi a).widen h,?_⟩
  intro i hi a d l
  obtain ⟨hd,hl⟩ := hs i hi a d l
  exact ⟨hd.widen h,hl.widen h⟩

def FrontStorage (xs : List (Row n)) (q : ℕ) : Prop :=
  let m := xs.length
  let b := rowBits xs
  SeedMatrix.Meter.arena n m b < 2^SeedMatrix.Meter.word n m b ∧
  StrictLP.Meter.registers (SeedMatrix.Meter.dim n) (SeedMatrix.Meter.count n)
    (SeedMatrix.Meter.heightBits n m b) ≤ SeedMatrix.Meter.word n m b ∧
  SeedMatrix.Meter.PurchaseRegisters xs q ∧
  Pack.Meter.arena n m < 2^Pack.Meter.word n m ∧
  2*(2*m) + n + 2*n + 2*m + 1 < 2^Pack.Meter.word n m

def Storage (xs : List (Row n)) (q f k s : ℕ) (eps eta : ℚ) (A : Job n) : Prop :=
  let b := precision xs f k s eps eta
  Encoded xs b ∧ q+2 < 2^width n b ∧ arena n xs.length s < 2^b ∧
    space n < 2^width n b ∧ A.w+1 ≤ b ∧
    DistanceStorage xs k b eps ∧ (q+2 < n → FrontStorage xs q)

theorem storage (hv : Valid xs) (hq : q = 2*f+extra eta f) (h : ℕ) :
    Storage xs q f k s eps eta (job (producers n) xs q f h k s eps eta) := by
  obtain ⟨he,hf,hk,hε,hη⟩ := precision_fits xs f k s eps eta
  refine ⟨he,by rw [hq]; exact budget_fit hf he.1 hη,address_bound _ _ _ _,
    width_addresses _ _,?_,distance_storage hv he hk hε,?_⟩
  · unfold job
    split
    · exact he.1
    · rename_i hn
      dsimp only
      rw [active_eq]
      exact (tape_capacity xs _ _ (inputBits xs f k eps eta) f s (by omega) (by omega)).1
  · intro hn
    exact ⟨SeedMatrix.Meter.address_fit _ _ _,(SeedMatrix.Meter.seed_width _ _ _).2.2,
      SeedMatrix.Meter.purchase_registers hv (by omega),Pack.Meter.fits _ _,
      (Pack.Meter.packing_registers _ _).2⟩

end LightEFTSpanners.Raw.Binary
