import LightEFTSpanners.CorrectedBinarySample
import LightEFTSpanners.CorrectedRuntimeSampleVoteExecutable

/-! Repeat the concrete sample test. Use an integer counter and exact
threshold comparison, so no division is required even on empty input. -/
namespace LightEFTSpanners.Raw.Binary
open CorrectedRuntime CorrectedRuntimeSampleVote
variable {n b : ℕ}

def count (W : ℕ) (Q E T : Mask n) (w : Weights n) (u v : Fin n) (t : Fraction) :
    List (Mask n) → ℕ × ℕ :=
  List.rec (0,arithmeticFee W) (fun S _ prev =>
    let z := check W Q E T S w u v t
    (prev.1+(if z.1 then 0 else 1),prev.2+z.2+2*arithmeticFee W))

def vote (W : ℕ) (Q E T : Mask n) (w : Weights n) (u v : Fin n) (t : Fraction)
    (m : ℕ) (draws : List (Mask n)) : Bool × ℕ :=
  let z := count W Q E T w u v t draws
  (finish z.1 m,z.2+4*arithmeticFee W)

def voteSlots (n m : ℕ) := 1 + m*(checkSlots n + 2) + 4

theorem count_le (W : ℕ) (Q E T : Mask n) (w : Weights n) (u v : Fin n) (t : Fraction)
    (draws : List (Mask n)) : (count W Q E T w u v t draws).1 ≤ draws.length := by
  induction draws with
  | nil => exact le_rfl
  | cons S ss ih =>
    change (count W Q E T w u v t ss).1 + (if _ then 0 else 1) ≤ ss.length+1
    split <;> omega

variable {xs : List (Row n)} {k : ℕ} {eps : ℚ} (hv : Valid xs) (he : Encoded xs b)
    (hk : k < 2^b) (heps : Fits b eps)
    (Q E T : Finset (Key n)) (u v : Fin n)
include hv he hk heps

theorem count_spec (draws : List (Finset (Key n))) :
    let W := width n b
    let t := introStretch eps k
    let r := count W (flags Q) (flags E) (flags T) (weights (weight xs)) u v (encode t)
      (draws.map flags)
    r.1 = (sampleWork Q E T (weight xs) (weight_nonneg hv) t s(u,v) draws).1 ∧
      r.2 = (1 + draws.length*(checkSlots n+2))*arithmeticFee W := by
  induction draws with
  | nil =>
    simp only [List.map_nil,sampleWork_nil,List.length_nil,zero_mul,add_zero,one_mul]
    exact ⟨rfl,rfl⟩
  | cons S ss ih =>
    obtain ⟨hval,hcost⟩ := ih
    obtain ⟨hz,ht⟩ := check_spec hv he hk heps Q E T S u v
    let W := width n b
    let t := introStretch eps k
    let prev := count W (flags Q) (flags E) (flags T) (weights (weight xs)) u v (encode t)
      (ss.map flags)
    let z := check W (flags Q) (flags E) (flags T) (flags S) (weights (weight xs)) u v (encode t)
    simp only [sampleWork_cons,List.map_cons,List.length_cons]
    change prev.1 + (if z.1 then 0 else 1) = _ ∧ prev.2+z.2+2*arithmeticFee W = _
    dsimp only [prev,z,W,t]
    rw [hval,hcost,hz,ht]
    exact ⟨rfl,by ring⟩

theorem vote_spec (draws : List (Finset (Key n))) :
    let W := width n b
    let t := introStretch eps k
    let r := vote W (flags Q) (flags E) (flags T) (weights (weight xs)) u v (encode t)
      draws.length (draws.map flags)
    (r.1 = true ↔ (1:ℚ)/8 ≤
      ((sampleWork Q E T (weight xs) (weight_nonneg hv) t s(u,v) draws).1:ℚ)/draws.length) ∧
    r.2 = voteSlots n draws.length * arithmeticFee W := by
  obtain ⟨hval,hcost⟩ := count_spec hv he hk heps Q E T u v draws
  simp only [vote,hval,hcost,finish_iff_ratio,voteSlots]
  exact ⟨trivial,(Nat.add_mul _ _ _).symm⟩

end LightEFTSpanners.Raw.Binary
