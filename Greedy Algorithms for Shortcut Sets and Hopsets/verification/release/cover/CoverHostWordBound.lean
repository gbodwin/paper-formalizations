import CoverPackedHost
import EncodePackedRequest

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM PriceInput MinCostFlow WordCodec

private theorem encodedInt_word_le {width bound : ℕ} {z : ℤ}
    (hOne : 1 ≤ bound) (hAbs : z.natAbs ≤ bound) (hRadix : bound < 2^width) :
    ∀ a ∈ encodeInt width z, a ≤ bound := by
  by_cases hZero : z.natAbs = 0
  · simp only [encodeInt,hZero,Nat.digits_zero,List.length_nil,List.mem_cons,List.not_mem_nil,or_false]
    rintro a (rfl | rfl)
    · split <;> omega
    · omega
  · simp only [encodeInt,Nat.digits_of_lt _ _ hZero (hAbs.trans_lt hRadix),List.length_cons,
      List.length_nil,List.mem_cons,List.not_mem_nil,or_false]
    rintro a (rfl | rfl | rfl)
    · split <;> omega
    · omega
    · exact hAbs

private theorem intBits_bound {z : ℤ} {bound : ℕ} (h : z.natAbs ≤ bound) :
    intBits z ≤ bound+2 :=
  Nat.add_le_add_right ((Nat.log_le_self 2 _).trans h) _

variable {n : ℕ} (q : Request n)

private theorem externalEdge_bounds (hDim : n ≤ q.arcs.length+1)
    (hData : q.DataBound (q.arcs.length+1) 1) {e : Edge} (he : e ∈ q.externalInstance.edges) :
    e.tail ≤ q.arcs.length+1 ∧ e.head ≤ q.arcs.length+1 ∧
    e.lower.natAbs ≤ q.arcs.length+1 ∧ e.upper.natAbs ≤ q.arcs.length+1 ∧
    e.cost.natAbs ≤ q.arcs.length+1 := by
  obtain ⟨ht,hh⟩ := q.externalInstance_valid.1 e he
  change e.tail < n at ht
  change e.head < n at hh
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  exact ⟨ht.le.trans hDim,hh.le.trans hDim,Nat.zero_le _,hData.capacity a ha,
    (hData.cost a ha).trans (by omega)⟩

private theorem externalDemand_bound (hData : q.DataBound (q.arcs.length+1) 1)
    {z : ℤ} (hz : z ∈ q.externalInstance.demand) : z.natAbs ≤ q.arcs.length+1 := by
  change z ∈ q.supply.toList at hz
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
  let v : Fin n := ⟨i.val,by simpa using i.isLt⟩
  have hEq : q.supply[v.val] = z := by
    simpa only [v,List.get_eq_getElem,Vector.getElem_toList] using hi
  exact hEq ▸ hData.supply v

/-- All prepared magnitudes on either cover request use a single radix limb. -/
theorem packed_magnitude_bound (hDim : n ≤ q.arcs.length+1)
    (hData : q.DataBound (q.arcs.length+1) 1) :
    ∀ x ∈ inputMagnitudes q.externalInstance, x ≤ q.arcs.length+1 := by
  intro x hx
  simp only [inputMagnitudes,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map] at hx
  rcases hx with rfl | rfl | ⟨e,he,hx⟩ | ⟨z,hz,rfl⟩
  · exact hDim
  · simp
  · obtain ⟨ht,hh,hl,hu,hc⟩ := externalEdge_bounds q hDim hData he
    change x ∈ [e.tail,e.head,e.lower.natAbs,e.upper.natAbs,e.cost.natAbs] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ht
    · exact hh
    · exact hl
    · exact hu
    · exact hc
  · exact externalDemand_bound q hData hz

/-- Encode the already prepared fields in a logarithmic host word width.
The two scans cost at most a linear number of field logarithms. -/
theorem packed_requestEncoding_bounds (hDim : n ≤ q.arcs.length+1)
    (hData : q.DataBound (q.arcs.length+1) 1) :
    let I := q.externalInstance
    let M := q.arcs.length+1
    I.bitLength ≤ 18*M^2 ∧
    fieldScanCost (inputMagnitudes I)+13*Nat.log 2 I.bitLength+53*(requestFields I).length+53 ≤
      53+6*M*(26*Nat.log 2 M+111) := by
  let I := q.externalInstance
  let M := q.arcs.length+1
  let ℓ := Nat.log 2 M
  let xs := inputMagnitudes I
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hLen : xs.length ≤ 6*M := by
    have hRows : I.edges.length = q.arcs.length := q.externalInstance_rows
    have hDemand : I.demand.length = n := q.externalInstance_valid.2
    change (inputMagnitudes I).length ≤ 6*M
    rw [inputMagnitudes_length,hRows,hDemand]
    dsimp [M]
    omega
  have hLog (a : ℕ) (ha : a ∈ xs) : Nat.log 2 a ≤ ℓ :=
    Nat.log_mono_right (packed_magnitude_bound q hDim hData a ha)
  have hBits : I.bitLength ≤ xs.length*(ℓ+2) := by
    rw [← inputMagnitudes_bits]
    change fieldBits xs ≤ _
    have h := List.sum_le_length_nsmul (xs.map (fun a => Nat.log 2 a+2)) (ℓ+2)
      (fun a ha => by
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
        exact Nat.add_le_add_right (hLog x hx) _)
    simpa [fieldBits,nsmul_eq_mul] using h
  have hScan : fieldScanCost xs ≤ xs.length*(13*ℓ+32) := by
    have h := List.sum_le_length_nsmul (xs.map (fun a => 13*Nat.log 2 a+32)) (13*ℓ+32)
      (fun a ha => by
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
        have := hLog x hx
        omega)
    simpa [fieldScanCost,nsmul_eq_mul] using h
  change I.bitLength ≤ 18*M^2 ∧
    fieldScanCost xs+13*Nat.log 2 I.bitLength+53*(requestFields I).length+53 ≤ 53+6*M*(26*ℓ+111)
  constructor
  · have hSmall : ℓ+2 ≤ 3*M := by have := Nat.log_le_self 2 M; omega
    calc
      _ ≤ xs.length*(ℓ+2) := hBits
      _ ≤ (6*M)*(3*M) := Nat.mul_le_mul hLen hSmall
      _ = _ := by ring
  · have hLogBits := (Nat.log_le_self 2 I.bitLength).trans hBits
    rw [requestFields_length]
    change fieldScanCost xs+13*Nat.log 2 I.bitLength+53*xs.length+53 ≤ _
    calc
      _ ≤ 53+xs.length*(26*ℓ+111) := by nlinarith only [hLogBits,hScan]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hLen) _

/-- Polynomially bounded encoding size and maximum word, including
the logarithmic limb-width header itself. -/
theorem packed_input_size_bound (hDim : n ≤ q.arcs.length+1)
    (hData : q.DataBound (q.arcs.length+1) 1) :
    let x := q.externalInstance.encode
    x.length+x.foldr max 0+2 ≤ 34*(q.arcs.length+1)^2 := by
  let I := q.externalInstance
  let M := q.arcs.length+1
  have hM : 1 ≤ M := by dsimp only [M]; omega
  have hN : I.n ≤ M := hDim
  have hRows : I.m = q.arcs.length := q.externalInstance_rows
  have hEdges : I.edges.length = q.arcs.length := q.externalInstance_rows
  have hDemands : I.demand.length = n := q.externalInstance_valid.2
  have hBits (e : Edge) (he : e ∈ I.edges) : e.bits ≤ 5*(M+2) := by
    obtain ⟨hTail,hHead,hLow,hHigh,hCost⟩ := externalEdge_bounds q hDim hData he
    have ht : intBits (e.tail : ℤ) ≤ M+2 := intBits_bound (by simpa using hTail)
    have hh : intBits (e.head : ℤ) ≤ M+2 := intBits_bound (by simpa using hHead)
    unfold Edge.bits
    have := intBits_bound hLow
    have := intBits_bound hHigh
    have := intBits_bound hCost
    omega
  have hEdgeBits : (I.edges.map Edge.bits).sum ≤ I.edges.length*(5*(M+2)) := by
    have h := List.sum_le_length_nsmul (I.edges.map Edge.bits) (5*(M+2))
      (fun b hb => by obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb; exact hBits e he)
    simpa [nsmul_eq_mul] using h
  have hDemandBits : (I.demand.map intBits).sum ≤ I.demand.length*(M+2) := by
    have h := List.sum_le_length_nsmul (I.demand.map intBits) (M+2)
      (fun b hb => by
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
        exact intBits_bound (externalDemand_bound q hData hz))
    simpa [nsmul_eq_mul] using h
  have hnBits : intBits (I.n : ℤ) ≤ M+2 := intBits_bound (by simpa using hN)
  have hm : I.m ≤ M := by rw [hRows]; dsimp only [M]; omega
  have hmBits : intBits (I.m : ℤ) ≤ M+2 := intBits_bound (by simpa using hm)
  have hB : I.bitLength ≤ 18*M^2 := by
    unfold Instance.bitLength
    have hCoeff : 5*I.edges.length+I.demand.length+2 ≤ 6*M := by
      rw [hEdges,hDemands]
      dsimp only [M] at hDim ⊢
      omega
    calc
      _ ≤ (5*I.edges.length+I.demand.length+2)*(M+2) := by nlinarith only [hnBits,hmBits,hEdgeBits,hDemandBits]
      _ ≤ (6*M)*(3*M) := Nat.mul_le_mul hCoeff (by omega)
      _ = _ := by ring
  have hWidth : I.limbWidth ≤ 19*M^2 := by
    have := Nat.log_le_self 2 I.bitLength
    have hSquare : 1 ≤ M^2 := Nat.one_le_pow _ _ (by omega)
    unfold Instance.limbWidth
    omega
  have hRadix : M < 2^I.limbWidth := q.rows_lt_externalRadix
  have hRowWords (e : Edge) (he : e ∈ I.edges) : ∀ x ∈ e.encode I.limbWidth, x ≤ M := by
    obtain ⟨hTail,hHead,hLow,hHigh,hCost⟩ := externalEdge_bounds q hDim hData he
    intro x hx
    simp only [Edge.encode,List.mem_cons,List.mem_append] at hx
    rcases hx with rfl | rfl | (hLowWord | hHighWord) | hCostWord
    · exact hTail
    · exact hHead
    · exact encodedInt_word_le hM hLow hRadix x hLowWord
    · exact encodedInt_word_le hM hHigh hRadix x hHighWord
    · exact encodedInt_word_le hM hCost hRadix x hCostWord
  have hEach : ∀ x ∈ I.encode, x ≤ max I.limbWidth M := by
    intro x hx
    simp only [Instance.encode,List.mem_cons,List.mem_append,List.mem_flatMap] at hx
    rcases hx with rfl | rfl | rfl | ⟨e,he,hx⟩ | ⟨z,hz,hx⟩
    · exact le_max_left _ _
    · exact hN.trans (le_max_right _ _)
    · exact hm.trans (le_max_right _ _)
    · exact (hRowWords e he x hx).trans (le_max_right _ _)
    · exact (encodedInt_word_le hM (externalDemand_bound q hData hz) hRadix x hx).trans (le_max_right _ _)
  have hMax (xs : List ℕ) (h : ∀ x ∈ xs, x ≤ max I.limbWidth M) :
      xs.foldr max 0 ≤ max I.limbWidth M := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      exact max_le (h x List.mem_cons_self) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))
  have hMSquare : M ≤ M^2 := by nlinarith only [hM,Nat.mul_le_mul_left M hM]
  have hBound := (hMax I.encode hEach).trans (max_le hWidth (by omega))
  have hLength := q.externalInput_words hData
  change I.encode.length+I.encode.foldr max 0+2 ≤ 34*M^2
  dsimp only [M] at hLength hDim hMSquare hM ⊢
  have hWords : I.encode.length ≤ 13*(q.arcs.length+1) := by
    change I.encode.length ≤ 3+10*q.arcs.length+3*n at hLength
    omega
  change I.encode.foldr max 0 ≤ 19*(q.arcs.length+1)^2 at hBound
  omega

/-- The guest word size is logarithmic in the generated row count.
The constant is that of the same solver program. -/
theorem packed_guestWidth_le (solver : WordRAMCostedSolver) (hDim : n ≤ q.arcs.length+1)
    (hData : q.DataBound (q.arcs.length+1) 1) :
    wordSize solver.wordConstant q.externalInstance.encode ≤
      solver.wordConstant*(2*Nat.log 2 (q.arcs.length+1)+8) := by
  let M := q.arcs.length+1
  let a := Nat.log 2 M+1
  let x := q.externalInstance.encode
  have hM : M < 2^a := Nat.lt_pow_succ_log_self (by decide) _
  have hSize : x.length+x.foldr max 0+2 < 2^(6+2*a) := by
    have h := packed_input_size_bound q hDim hData
    change x.length+x.foldr max 0+2 ≤ 34*M^2 at h
    rw [pow_add,Nat.mul_comm 2 a,pow_mul]
    have hSquare : M^2 < (2^a)^2 := Nat.pow_lt_pow_left hM (by decide)
    norm_num only [Nat.reducePow]
    omega
  have hPositive : x.length+x.foldr max 0+2 ≠ 0 := by omega
  have hLog := Nat.log_lt_of_lt_pow hPositive hSize
  unfold wordSize
  apply Nat.mul_le_mul_left
  change Nat.log 2 (x.length+x.foldr max 0+2)+1 ≤ 2*Nat.log 2 M+8
  dsimp only [a] at hLog
  omega

/-- Three host bits beyond a common exponent bound suffice for both
successive fresh solver regions. -/
theorem successive_guest_buffers {heap w₁ w₂ b : ℕ} (hHeap : heap ≤ 2^b)
    (h₁ : w₁ ≤ b) (h₂ : w₂ ≤ b) :
    heap+2^(w₁+1)+2 ≤ (2:ℕ)^(b+3) ∧
    (heap+1+2^w₁)+2^(w₂+1)+2 ≤ (2:ℕ)^(b+3) := by
  have hPow₁ : (2:ℕ)^w₁ ≤ 2^b := Nat.pow_le_pow_right (by decide) h₁
  have hPow₂ : (2:ℕ)^w₂ ≤ 2^b := Nat.pow_le_pow_right (by decide) h₂
  have hPos : 0 < (2:ℕ)^b := Nat.two_pow_pos _
  rw [pow_add (2:ℕ) w₁ 1,pow_add (2:ℕ) w₂ 1,pow_add (2:ℕ) b 3]
  norm_num only [pow_one,Nat.reducePow]
  omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
