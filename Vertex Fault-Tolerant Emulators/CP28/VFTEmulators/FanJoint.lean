import VFTEmulators.FanPairs
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

def total (I : Type) [Fintype I] (D : ℕ) := Fintype.card (FilterFan.Tape I D)
theorem safeTape {I : Type} [Fintype I] {D b : ℕ} {S B : Finset I} {P : Finset (I × I)}
    {a : I → ℕ} {z : FilterFan.Tape I D} (ok : z ∉ hazards D b S B P a) :
    100*(S.filter fun i => FilterFan.wins a i z).card ≤ b ∧
    (∀ i ∈ B, ¬ FilterFan.wins a i z) ∧
    (∀ i j, (i,j) ∈ P → FilterFan.wins a i z → ¬ FilterFan.wins a j z) := by
  unfold hazards at ok
  simp only [mem_union,not_or] at ok
  have hit (i) (h : FilterFan.wins a i z) : z ∈ FilterFan.event D a i :=
    mem_filter.mpr ⟨mem_univ _,h⟩
  exact ⟨le_of_not_gt fun g => ok.1.1 (mem_filter.mpr ⟨mem_univ _,g⟩),
    fun i g h => ok.1.2 (mem_biUnion.mpr ⟨i,g,hit i h⟩),
    fun i j g h k => ok.2 (mem_biUnion.mpr ⟨(i,j),g,mem_inter.mpr ⟨hit i h,hit j k⟩⟩)⟩
abbrev Sample (m p s : ℕ) := FilterFan.Tape (Coin (N m p)) (s^84)
def riskSet (p s : ℕ) := hazards (s^84) (s^40) (potential J p) (banned J p) (pairs J p) (slots s)
def winners {s : ℕ} (z : Sample m p s) := (potential J p).filter fun q => FilterFan.wins (slots s) q z
theorem controlSet {s : ℕ} (hs : 0 < s) (eq : m = s^40) (cap : Cap J (s^5)) :
    s * (riskSet J p s).card ≤ 24684000000 * total (Coin (N m p)) (s^84) := by
  refine scaled (C := 242000000) (potential J p) (banned J p) (pairs J p) (slots s) hs ?_ (different J)
    ((overall J hs eq cap).trans (Nat.mul_le_mul_right _ (by decide)))
    ((banSum J hs eq cap).trans (Nat.mul_le_mul_right _ (by decide)))
    (pairSum J hs eq cap)
  intro i
  apply Nat.pow_le_pow_right hs
  unfold tax;split <;> decide
theorem clean {s : ℕ} (eq : m = s^40) (z : Sample m p s) (low : z ∉ riskSet J p s)
    (sub : R ⊆ winners J z) : Good J R := by
  have avoid := safeTape low
  have hit (q) (h : q ∈ R) : q ∈ potential J p ∧ FilterFan.wins (slots s) q z := mem_filter.mp (sub h)
  have noBad (q) (h : q ∈ R) : benign (role q.1) (role q.2.1) = true ∧
      (xy (shape q) → graphTest (· < 7) (shape q) = true) := by
    have no : bad (shape q) ≠ true := fun g =>
      avoid.2.1 q (mem_filter.mpr ⟨(hit q h).1,g⟩) (hit q h).2
    unfold bad at no
    change (!benign (role q.1) (role q.2.1) || (xy (shape q) && !graphTest (· < 7) (shape q))) ≠ true at no
    revert no;cases benign (role q.1) (role q.2.1) <;> cases xy (shape q) <;> cases graphTest (· < 7) (shape q) <;> decide
  constructor
  · apply (Nat.mul_le_mul_left 100 (card_le_card sub)).trans
    exact avoid.1.trans_eq eq.symm
  · exact fun q g => safeChord q (noBad q g).1
  intro q g i j l
  have yes := XY l
  have y := (readAll J _ (hit q g).1).mp ((noBad q g).2 yes)
  refine ⟨by simpa using y,?_⟩
  intro d hd e hx
  exact avoid.2.2 q d (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_filter.mpr ⟨(hit q g).1,yes⟩,(hit d hd).1⟩,e,i,j,l,hx⟩)
    (hit q g).2 (hit d hd).2

end
end VFTEmulators.Gadget
