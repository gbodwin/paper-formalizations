import LightEFTSpanners.CorrectedBinaryVote

/-! A host visit reads an eligibility flag. In the eligible case the
record points to a stored host mask and its draw list. Counting successful
votes agrees with insertion into the original host set because the
producer enumerates each component exactly once. -/
namespace LightEFTSpanners.Raw.Binary
open CorrectedExecution CorrectedRuntime CorrectedVoting
variable {n b m : ℕ} {J : Type*} [DecidableEq J]

abbrev Visit (n : ℕ) := Option (Mask n × List (Mask n))

def visits (eligible : Key n → Finset J) (host : J → Finset (Key n))
    (a : Assignment (Fin n) J m) (e : Key n) (js : List J) : List (Visit n) :=
  js.map (fun j => if j ∈ eligible e then
    some (flags (host j),(List.ofFn (a e j)).map flags) else none)

def tally (W m : ℕ) (Q E : Mask n) (w : Weights n) (u v : Fin n) (t : Fraction) :
    List (Visit n) → ℕ × ℕ :=
  List.rec (0,arithmeticFee W) (fun item _ prev =>
    match item with
    | none => (prev.1,prev.2+arithmeticFee W)
    | some (T,draws) =>
      let z := vote W Q E T w u v t m draws
      (prev.1+(if z.1 then 1 else 0),prev.2+z.2+4*arithmeticFee W))

def tallySlots (n m j : ℕ) := 1+j*(voteSlots n m + 4)

theorem tally_none (W m : ℕ) (Q E : Mask n) (w : Weights n) (u v : Fin n)
    (t : Fraction) (rest : List (Visit n)) :
    tally W m Q E w u v t (none::rest) =
      let prev := tally W m Q E w u v t rest
      (prev.1,prev.2+arithmeticFee W) := rfl

theorem tally_some (W m : ℕ) (Q E T : Mask n) (w : Weights n) (u v : Fin n)
    (t : Fraction) (rest : List (Visit n)) (draws : List (Mask n)) :
    tally W m Q E w u v t (some (T,draws)::rest) =
      let prev := tally W m Q E w u v t rest
      let z := vote W Q E T w u v t m draws
      (prev.1+(if z.1 then 1 else 0),prev.2+z.2+4*arithmeticFee W) := rfl

set_option maxHeartbeats 600000 in
theorem tally_spec {xs : List (Row n)} {k : ℕ} {eps : ℚ} (hv : Valid xs) (he : Encoded xs b)
    (hk : k < 2^b) (heps : Fits b eps) (Q E : Finset (Key n)) (u v : Fin n)
    (eligible : Key n → Finset J) (host : J → Finset (Key n))
    (a : Assignment (Fin n) J m) (js : List J) (hd : js.Nodup) :
    let W := width n b
    let t := introStretch eps k
    let r := tally W m (flags Q) (flags E) (weights (weight xs)) u v (encode t)
      (visits eligible host a s(u,v) js)
    let z := CorrectedExecution.hostWork Q (weight xs) (weight_nonneg hv) t
      eligible host (assignmentTape a) E s(u,v) js
    r.1 = z.1.card ∧ r.2 ≤ tallySlots n m js.length * arithmeticFee W := by
  induction js with
  | nil =>
    simp only [visits,List.map_nil,CorrectedExecution.hostWork_nil,Finset.card_empty,
      tallySlots,List.length_nil,zero_mul,add_zero,one_mul]
    exact ⟨rfl,le_rfl⟩
  | cons j js ih =>
    obtain ⟨hj,hd⟩ := List.nodup_cons.mp hd
    obtain ⟨hval,hcost⟩ := ih hd
    unfold visits at hval hcost
    have hn : j ∉ (CorrectedExecution.hostWork Q (weight xs) (weight_nonneg hv)
        (introStretch eps k) eligible host (assignmentTape a) E s(u,v) js).1 := by
      rw [CorrectedExecution.hostWork_value]
      exact fun h => hj (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
    have hc : tallySlots n m (j::js).length =
        tallySlots n m js.length + voteSlots n m + 4 := by
      rw [List.length_cons,tallySlots,tallySlots]
      ring
    dsimp only
    rw [CorrectedExecution.hostWork_cons,visits,List.map_cons,hc]
    by_cases hel : j ∈ eligible s(u,v)
    · simp only [hel,ite_true,tally_some]
      obtain ⟨hvot,ht⟩ := vote_spec hv he hk heps Q E (host j) u v (List.ofFn (a s(u,v) j))
      simp only [List.length_ofFn] at hvot ht
      constructor
      · rw [hval]
        simp only [assignmentTape,List.length_ofFn,hvot]
        split
        · rw [Finset.card_insert_of_notMem hn]
        · simp
      · rw [ht,add_mul,add_mul]
        exact Nat.add_le_add_right (Nat.add_le_add_right hcost _) _
    · simp only [hel,ite_false,tally_none]
      refine ⟨hval,?_⟩
      rw [add_mul,add_mul]
      omega

end LightEFTSpanners.Raw.Binary
