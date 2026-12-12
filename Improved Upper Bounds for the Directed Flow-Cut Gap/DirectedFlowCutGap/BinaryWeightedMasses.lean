import DirectedFlowCutGap.BinaryRational
import DirectedFlowCutGap.BinaryWeightedChoice
import DirectedFlowCutGap.RawWeightedMasses

/-! Construct the weighted ticket table with explicit binary operations. -/
namespace DirectedFlowCutGap.BinaryWeightedMasses

open BinaryArithmetic
open BinaryRational (Fraction decode)

def scale (den : Bits) : List (Bits × Bits) → List (Bits × Bits) × ℕ
  | [] => ([],1)
  | (label,mass)::rest =>
    let r := scale den rest
    let m := mulCanonical den mass
    ((label,m.1)::r.1,r.2+m.2+8)

structure Packed where
  denominator : Bits
  masses : List (Bits × Bits)
  steps : ℕ

def encode : List (Bits × Fraction) → Packed
  | [] => ⟨[true],[],1⟩
  | (label,frac)::rest =>
    let r := encode rest
    let den := mulCanonical frac.den r.denominator
    let mass := mulCanonical frac.num r.denominator
    let scaled := scale frac.den r.masses
    ⟨den.1,(label,mass.1)::scaled.1,r.steps+den.2+mass.2+scaled.2+16⟩

def sourceMeaning (xs : List (Bits × Fraction)) : List (ℕ × RawNonnegativeRational.Code) :=
  xs.map fun x => (value x.1,decode x.2)

theorem scale_value (den : Bits) (xs : List (Bits × Bits)) :
    BinaryWeightedChoice.meaning (scale den xs).1 =
      RawWeightedMasses.scale (value den) (BinaryWeightedChoice.meaning xs) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨label,mass⟩
    simp [scale,RawWeightedMasses.scale,BinaryWeightedChoice.meaning,canonical_values] at ih ⊢
    rw [ih]

theorem encode_value (xs : List (Bits × Fraction)) :
    (value (encode xs).denominator,BinaryWeightedChoice.meaning (encode xs).masses) =
      RawWeightedMasses.encode (sourceMeaning xs) := by
  induction xs with
  | nil => decide
  | cons x rest ih =>
    rcases x with ⟨label,frac⟩
    let raw := RawWeightedMasses.encode (sourceMeaning rest)
    let state := encode rest
    have hd : value state.denominator = raw.1 := congrArg Prod.fst ih
    have hm : BinaryWeightedChoice.meaning state.masses = raw.2 := congrArg Prod.snd ih
    change (value (mulCanonical frac.den state.denominator).1,
      (value label,value (mulCanonical frac.num state.denominator).1)::
        BinaryWeightedChoice.meaning (scale frac.den state.masses).1) =
      (value frac.den*raw.1, (value label,value frac.num*raw.1)::
        RawWeightedMasses.scale (value frac.den) raw.2)
    rw [(canonical_values frac.den state.denominator).2.1,
      (canonical_values frac.num state.denominator).2.1, scale_value, hd, hm]

/-- For normalized masses, the common denominator equals the number of tickets. -/
theorem normalized_ticket_count (xs : List (Bits × Fraction))
    (normalized : RawWeightedMasses.selectedValue (sourceMeaning xs) (fun _ => true) = 1) :
    IntegerWeightedChoice.total (BinaryWeightedChoice.meaning (encode xs).masses) =
      value (encode xs).denominator := by
  have denominator : value (encode xs).denominator = (RawWeightedMasses.encode (sourceMeaning xs)).1 :=
    congrArg Prod.fst (encode_value xs)
  have masses : BinaryWeightedChoice.meaning (encode xs).masses =
      (RawWeightedMasses.encode (sourceMeaning xs)).2 := congrArg Prod.snd (encode_value xs)
  rw [masses,denominator]
  have total := RawWeightedMasses.encode_total (sourceMeaning xs)
  rw [normalized,mul_one] at total
  exact_mod_cast total

theorem scale_labels (den : Bits) (xs : List (Bits × Bits)) :
    (scale den xs).1.map Prod.fst = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x
    simp [scale,ih]

theorem encode_labels (xs : List (Bits × Fraction)) :
    (encode xs).masses.map Prod.fst = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x
    simp [encode,scale_labels,ih]

private theorem mul_width (x y : Bits) : (mulCanonical x y).1.length ≤ x.length+y.length := by
  rw [(canonical_values x y).2.2.2]
  apply Nat.size_le.mpr
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (value_lt x) (value_lt y)

private theorem scale_width (den : Bits) (xs : List (Bits × Bits)) (B : ℕ)
    (within : ∀ x ∈ xs, x.2.length ≤ B) :
    ∀ x ∈ (scale den xs).1, x.2.length ≤ den.length+B := by
  induction xs with
  | nil => simp [scale]
  | cons x rest ih =>
    rcases x with ⟨label,mass⟩
    intro y there
    simp only [scale,List.mem_cons] at there
    rcases there with rfl | member
    · exact (mul_width den mass).trans (Nat.add_le_add_left (within _ List.mem_cons_self) _)
    · exact ih (fun z hz => within z (List.mem_cons_of_mem _ hz)) y member

theorem encode_length (xs : List (Bits × Fraction)) :
    (encode xs).masses.length = xs.length := by
  simpa only [List.length_map] using congrArg List.length (encode_labels xs)

theorem encode_width (xs : List (Bits × Fraction)) (B : ℕ)
    (bounded : ∀ x ∈ xs, x.2.num.length ≤ B ∧ x.2.den.length ≤ B) :
    (encode xs).denominator.length ≤ xs.length*B+1 ∧
      ∀ x ∈ (encode xs).masses, x.2.length ≤ xs.length*B+1 := by
  induction xs with
  | nil => simp [encode]
  | cons x rest ih =>
    rcases x with ⟨label,frac⟩
    have widths := bounded _ List.mem_cons_self
    obtain ⟨denWidth,massWidths⟩ := ih (fun y hy => bounded y (List.mem_cons_of_mem _ hy))
    have extend (b : ℕ) (hb : b ≤ B) : b+(rest.length*B+1) ≤ (rest.length+1)*B+1 := by
      rw [Nat.add_mul,Nat.one_mul]
      omega
    constructor
    · exact (mul_width frac.den (encode rest).denominator).trans
        ((Nat.add_le_add_left denWidth _).trans (extend _ widths.2))
    · intro y member
      simp only [encode,List.mem_cons] at member
      rcases member with rfl | scaled
      · exact (mul_width frac.num (encode rest).denominator).trans
          ((Nat.add_le_add_left denWidth _).trans (extend _ widths.1))
      · exact (scale_width _ _ _ massWidths y scaled).trans (extend _ widths.2)

private def unitCost (H : ℕ) : ℕ := 512*(H+1)^2+16

private theorem scale_paid (den : Bits) (xs : List (Bits × Bits)) (H : ℕ)
    (denWidth : den.length ≤ H) (fits : ∀ x ∈ xs, x.2.length ≤ H) :
    (scale den xs).2 ≤ (xs.length+1)*unitCost H := by
  induction xs with
  | nil => simp [scale,unitCost]
  | cons x rest ih =>
    rcases x with ⟨label,mass⟩
    have one : (mulCanonical den mass).2 ≤ 512*(H+1)^2 :=
      (canonical_charges denWidth (fits _ List.mem_cons_self)).2
    have sub := ih (fun y hy => fits y (List.mem_cons_of_mem _ hy))
    change (scale den rest).2 + (mulCanonical den mass).2 + 8 ≤ (rest.length+1+1)*unitCost H
    rw [Nat.add_mul,Nat.one_mul]
    unfold unitCost at sub ⊢
    omega

private theorem encode_paid_aux (xs : List (Bits × Fraction)) (B H : ℕ)
    (bounded : ∀ x ∈ xs, x.2.num.length ≤ B ∧ x.2.den.length ≤ B)
    (fit : xs.length*B+1 ≤ H) : (encode xs).steps ≤ (xs.length+1)^2*unitCost H := by
  induction xs with
  | nil => simp [encode,unitCost]
  | cons x rest ih =>
    rcases x with ⟨label,frac⟩
    have head := bounded _ List.mem_cons_self
    have tail := fun y hy => bounded y (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at fit
    have denWidth := (encode_width rest B tail).1.trans (by omega : rest.length*B+1 ≤ H)
    have numWidth : frac.num.length ≤ H := head.1.trans (by omega)
    have newDenWidth : frac.den.length ≤ H := head.2.trans (by omega)
    have denCost := (canonical_charges newDenWidth denWidth).2
    have numCost := (canonical_charges numWidth denWidth).2
    have width := (encode_width rest B tail).2
    have scaleCost := scale_paid frac.den (encode rest).masses H newDenWidth (fun y hy => (width y hy).trans (by omega))
    rw [encode_length] at scaleCost
    have sub := ih tail (by omega)
    simp only [encode,List.length_cons]
    let c := unitCost H
    have both : (mulCanonical frac.den (encode rest).denominator).2 +
      (mulCanonical frac.num (encode rest).denominator).2 + 16 ≤ 2*c := by
      dsimp [c,unitCost]
      omega
    nlinarith only [sub,scaleCost,both,show 0 ≤ rest.length*c from Nat.zero_le _]

theorem encode_paid (xs : List (Bits × Fraction)) (B : ℕ)
    (bounded : ∀ x ∈ xs, x.2.num.length ≤ B ∧ x.2.den.length ≤ B) :
    (encode xs).steps ≤ (xs.length+1)^2*(512*(xs.length*B+2)^2+16) := by
  simpa only [unitCost,Nat.add_assoc,Nat.reduceAdd] using
    encode_paid_aux xs B (xs.length*B+1) bounded le_rfl

def chooseFromCertificate (xs : List (Bits × Fraction)) (ticket : Bits) : Option Bits × ℕ :=
  let prepared := encode xs
  let reached := BinaryWeightedChoice.choose prepared.masses ticket
  (reached.1,prepared.steps+reached.2+8)

theorem chooseFromCertificate_value (xs : List (Bits × Fraction)) (ticket : Bits) :
    (chooseFromCertificate xs ticket).1.map value =
      IntegerWeightedChoice.choose (RawWeightedMasses.encode (sourceMeaning xs)).2 (value ticket) := by
  unfold chooseFromCertificate
  dsimp only
  rw [BinaryWeightedChoice.choose_refines]
  exact congrArg (fun mass => IntegerWeightedChoice.choose mass (value ticket))
    (congrArg Prod.snd (encode_value xs))

theorem chooseFromCertificate_paid (xs : List (Bits × Fraction)) (ticket : Bits) (B C : ℕ)
    (bounded : ∀ x ∈ xs, x.2.num.length ≤ B ∧ x.2.den.length ≤ B)
    (labels : ∀ x ∈ xs, x.1.length ≤ C) (fits : ticket.length ≤ xs.length*B+1) :
    (chooseFromCertificate xs ticket).2 ≤
      (xs.length+1)^2*(512*(xs.length*B+2)^2+16) +
        xs.length*(160*(xs.length*B+2)+4*C+16)+9 := by
  have fields (x : Bits × Bits) (member : x ∈ (encode xs).masses) :
      x.1.length ≤ C ∧ x.2.length ≤ xs.length*B+1 := by
    have found : x.1 ∈ xs.map Prod.fst := by
      rw [← encode_labels xs]
      exact List.mem_map.mpr ⟨x,member,rfl⟩
    obtain ⟨y,within,equal⟩ := List.mem_map.mp found
    exact ⟨equal ▸ labels y within,(encode_width xs B bounded).2 x member⟩
  have chosen := BinaryWeightedChoice.choose_bound (encode xs).masses ticket (xs.length*B+1) C fits fields
  rw [encode_length] at chosen
  simp only [Nat.add_assoc,Nat.reduceAdd] at chosen ⊢
  simp only [chooseFromCertificate]
  have saved := encode_paid xs B bounded
  omega

end DirectedFlowCutGap.BinaryWeightedMasses
