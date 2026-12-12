import LightEFTSpanners.CorrectedBinaryEdges

/-! A pointwise refinement of the random controller, including rejected
words, the original record order and the charge for scanning the output.
The cost covers the frame loop and final scan. Encoding the input frames
and producing the seed and forests are separate. -/
namespace LightEFTSpanners.Raw.Binary
open CorrectedRuntime CorrectedVoting Hosts StoredForestHosts Fair
variable {n b q : ℕ}

def extract (xs : List (Row n)) (E : Mask n) :=
  xs.filter fun r => get E r.u r.v

theorem extract_flags (xs : List (Row n)) (E : Finset (Key n)) :
    extract xs (flags E) = restrictRows xs E := by
  simp only [extract,flags,get_grid,restrictRows,Row.key]
  rfl

def outputSlots (m : ℕ) := 1+8*m

def compute {J : Type*} [Fintype J] [DecidableEq J]
    (xs : List (Row n)) (b : ℕ) (z : SeedData n)
    (js : List J) (eligible : Key n → Finset J) (host : J → Finset (Key n))
    (f h k s : ℕ) (eps : ℚ) :
    Decoder (TapeWords (Fin n) J (reps n (s+1))
      (wordWidth n f s J (order xs z).length) (order xs z).length) (List (Row n) × ℕ) :=
  let l := order xs z
  let Q := (seedKeys xs z).toFinset
  let W := Binary.width n b
  let m := reps n (s+1)
  (decode J f m (wordWidth n f s J l.length) l).map fun a =>
    let r := loop W m h (flags Q) (weights (weight xs)) (encode (introStretch eps k))
      (frames js eligible host a l)
    (extract xs r.1,r.2+outputSlots xs.length * arithmeticFee W)

def controllerBound (n b s j d : ℕ) :=
  (loopSlots n (128*(s+1+5)*n+1) j d + outputSlots d)*arithmeticFee (Binary.width n b)

set_option maxHeartbeats 800000 in
theorem compute_spec {J : Type*} [Fintype J] [DecidableEq J]
    {xs : List (Row n)} (hv : Valid xs) (he : Encoded xs b) (z : SeedData n)
    (js : List J) (hd : js.Nodup) (eligible : Key n → Finset J) (host : J → Finset (Key n))
    (f h k s : ℕ) (eps : ℚ) (hk : k < 2^b) (heps : Fits b eps) :
    let dec := compute xs b z js eligible host f h k s eps
    let ref := fairRun xs hv z js eligible host f h k s eps
    ∀ x, dec.ok x = ref.ok x ∧ (dec.value x).1 = (ref.value x).rows ∧
      (dec.value x).2 ≤ controllerBound n b s js.length xs.length := by
  intro dec ref x
  let l := order xs z
  let Q := (seedKeys xs z).toFinset
  let a := (decode J f (reps n (s+1)) (wordWidth n f s J l.length) l).value x
  obtain ⟨heq,hcost⟩ := loop_spec hv he hk heps Q h eligible host a js hd l
  refine ⟨rfl,?_,?_⟩
  · exact (congrArg (extract xs) heq).trans (extract_flags _ _)
  · apply (Nat.add_le_add_right hcost (outputSlots xs.length * arithmeticFee (Binary.width n b))).trans
    rw [← Nat.add_mul,controllerBound,reps_eq]
    have hl : l.length ≤ xs.length := by
      rw [show l = (candidates xs (seedKeys xs z)).1 from rfl,candidates_value,List.length_map]
      exact prepare_length _ _
    unfold loopSlots
    gcongr

end LightEFTSpanners.Raw.Binary
