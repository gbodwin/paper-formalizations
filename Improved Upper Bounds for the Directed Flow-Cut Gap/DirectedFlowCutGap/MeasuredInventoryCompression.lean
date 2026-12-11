import DirectedFlowCutGap.MeasuredInventorySignature

/-! Filter a list of candidate states using canonical binary count vectors.
The ledger covers the reached comparisons and branch visits. -/
namespace DirectedFlowCutGap.MeasuredInventoryCompression

open BinaryArithmetic (Bits value)
open MeasuredInventorySignature (equalKeys equalKeys_spec keys keys_spec)

def contains {A : Type} {k : Nat} (target : Vector Bits k) : List (Vector Bits k × A) → Bool × Nat
  | [] => (false,0)
  | (key,_)::rest =>
    let checked := equalKeys target key
    if checked.1 then (true,checked.2+1)
    else
      let later := contains target rest
      (later.1,checked.2+1+later.2)

theorem contains_spec {A : Type} {k B : Nat} (target : Vector Bits k)
    (rows : List (Vector Bits k × A)) (targetFits : ∀ i : Fin k, target[i.val].length ≤ B)
    (fits : ∀ row ∈ rows, ∀ i : Fin k, row.1[i.val].length ≤ B) :
    ((contains target rows).1 = true ↔ ∃ row ∈ rows, row.1.map value = target.map value) ∧
      (contains target rows).2 ≤ rows.length*(k*(16*(B+1))+1) := by
  induction rows with
  | nil => simp [contains]
  | cons head tail ih =>
    rcases head with ⟨key,entry⟩
    have headFits := fits (key,entry) List.mem_cons_self
    have later := ih (fun row member => fits row (List.mem_cons_of_mem _ member))
    have current := equalKeys_spec target key targetFits headFits
    by_cases hit : (equalKeys target key).1 = true
    · simp only [contains,hit,ite_true]
      refine ⟨⟨fun _ => ⟨(key,entry),List.mem_cons_self,(current.1.mp hit).symm⟩,fun _ => trivial⟩,?_⟩
      rw [List.length_cons,Nat.add_mul,one_mul]
      omega
    · have miss := Bool.eq_false_iff.mpr hit
      simp only [contains,miss,Bool.false_eq_true,ite_false]
      rw [later.1]
      refine ⟨?_,?_⟩
      · simp only [List.mem_cons,or_and_right,exists_or]
        constructor
        · rintro ⟨row,member,same⟩
          exact Or.inr ⟨row,member,same⟩
        · rintro (⟨row,rfl,same⟩ | stored)
          · exact (hit (current.1.mpr same.symm)).elim
          · exact stored
      · rw [List.length_cons,Nat.add_mul,one_mul]
        omega

def retain {A : Type} {k : Nat} : List (Vector Bits k × A) → List (Vector Bits k × A) × Nat
  | [] => ([],0)
  | row::tail =>
    let previous := retain tail
    let checked := contains row.1 previous.1
    let rows := if checked.1 then previous.1 else row::previous.1
    (rows,previous.2+checked.2+1)

theorem retain_subset {A : Type} {k : Nat} (rows : List (Vector Bits k × A)) :
    (retain rows).1 ⊆ rows := by
  induction rows with
  | nil => simp [retain]
  | cons row tail ih =>
    intro entry member
    by_cases hit : (contains row.1 (retain tail).1).1 = true
    · simp only [retain,hit,ite_true] at member
      exact List.mem_cons_of_mem _ (ih member)
    · simp only [retain,Bool.eq_false_iff.mpr hit,Bool.false_eq_true,ite_false] at member
      exact (List.mem_cons.mp member).elim (fun equal => equal.symm ▸ List.mem_cons_self)
        (fun inTail => List.mem_cons_of_mem _ (ih inTail))

theorem retain_length {A : Type} {k : Nat} (rows : List (Vector Bits k × A)) :
    (retain rows).1.length ≤ rows.length := by
  induction rows with
  | nil => simp [retain]
  | cons row tail ih =>
    by_cases hit : (contains row.1 (retain tail).1).1 = true
    · simpa only [retain,hit,ite_true,List.length_cons] using ih.trans (Nat.le_succ tail.length)
    · simpa only [retain,Bool.eq_false_iff.mpr hit,Bool.false_eq_true,ite_false,List.length_cons]
        using Nat.add_le_add_right ih 1

theorem retain_spec {A : Type} {k B : Nat} (rows : List (Vector Bits k × A))
    (fits : ∀ row ∈ rows, ∀ i : Fin k, row.1[i.val].length ≤ B) :
    (∀ row ∈ rows, ∃ chosen ∈ (retain rows).1, chosen.1.map value = row.1.map value) ∧
      ((retain rows).1.map fun row => row.1.map value).Nodup ∧
      (retain rows).2 ≤ rows.length*(rows.length*(k*(16*(B+1))+1)+1) := by
  induction rows with
  | nil => simp [retain]
  | cons row tail ih =>
    let C := k*(16*(B+1))+1
    have tailFits : ∀ choice ∈ tail, ∀ i : Fin k, choice.1[i.val].length ≤ B :=
      fun choice member => fits choice (List.mem_cons_of_mem _ member)
    obtain ⟨coverage,distinct,steps⟩ := ih tailFits
    have sub := retain_subset tail
    have len := retain_length tail
    have checked := contains_spec row.1 (retain tail).1 (fits row List.mem_cons_self)
      (fun choice member => tailFits choice (sub member))
    have compareSteps : (contains row.1 (retain tail).1).2 ≤ tail.length*C :=
      checked.2.trans (Nat.mul_le_mul_right C len)
    have cost : (retain tail).2+(contains row.1 (retain tail).1).2+1 ≤
        (tail.length+1)*((tail.length+1)*C+1) := by
      have expanded :
          (tail.length+1)*((tail.length+1)*C+1) =
            tail.length*(tail.length*C+1)+tail.length*C+(tail.length*C+C+1) := by ring
      rw [expanded]
      change (retain tail).2 ≤ tail.length*(tail.length*C+1) at steps
      omega
    by_cases hit : (contains row.1 (retain tail).1).1 = true
    · simp only [retain,hit,ite_true,List.length_cons]
      refine ⟨?_,distinct,cost⟩
      intro choice member
      rcases List.mem_cons.mp member with rfl | inTail
      · exact checked.1.mp hit
      · exact coverage choice inTail
    · simp only [retain,Bool.eq_false_iff.mpr hit,Bool.false_eq_true,ite_false,List.length_cons]
      refine ⟨?_,?_,cost⟩
      · intro choice member
        rcases List.mem_cons.mp member with rfl | inTail
        · exact ⟨choice,List.mem_cons_self,rfl⟩
        · obtain ⟨chosen,kept,same⟩ := coverage choice inTail
          exact ⟨chosen,List.mem_cons_of_mem _ kept,same⟩
      · simp only [List.map_cons,List.nodup_cons]
        exact ⟨fun member => hit (checked.1.mpr (List.mem_map.mp member)),distinct⟩

def compress {C : Type} {k : Nat} (present : C → Fin k → Bool) (families : List (List C)) :
    List (List C) × Nat :=
  let scored := families.map fun family => (keys present family,family)
  let kept := retain (scored.map fun row => (row.1.1,row.2))
  (kept.1.map Prod.snd,kept.2+(scored.map fun row => row.1.2).sum)

private theorem totalFee_le {A : Type} (fee : A → Nat) (items : List A) (B : Nat)
    (bounded : ∀ item ∈ items, fee item ≤ B) : (items.map fee).sum ≤ items.length*B := by
  induction items with
  | nil => simp
  | cons item rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    have head := bounded item List.mem_cons_self
    have tail := ih (fun other member => bounded other (List.mem_cons_of_mem _ member))
    omega

theorem compress_spec {C : Type} {k T : Nat} (present : C → Fin k → Bool)
    (families : List (List C)) (fits : ∀ L ∈ families, L.length ≤ T) :
    (compress present families).1 ⊆ families ∧
      (∀ L ∈ families, ∃ R ∈ (compress present families).1,
        UniformInventorySignatures.signature present R = UniformInventorySignatures.signature present L) ∧
      (((compress present families).1).map (UniformInventorySignatures.signature present)).Nodup ∧
      (compress present families).2 ≤
        families.length*(families.length*(k*(16*(T.size+1))+1)+1+k*MeasuredInventorySignature.countBudget T) := by
  let scored := families.map fun family => (keys present family,family)
  let rows := scored.map fun row => (row.1.1,row.2)
  let output := retain rows
  have rowMap : rows = families.map (fun L => ((keys present L).1,L)) := by
    simp only [rows,scored,List.map_map,Function.comp_def]
  have width (row : Vector Bits k × List C) (stored : row ∈ rows) :
      ∀ i : Fin k, row.1[i.val].length ≤ T.size := by
    rw [rowMap] at stored
    obtain ⟨L,listed,rfl⟩ := List.mem_map.mp stored
    exact fun i => ((keys_spec present L).2.1 i).trans (Nat.size_le_size (fits L listed))
  obtain ⟨covered,distinct,scans⟩ := retain_spec rows width
  have countSteps : (scored.map fun row => row.1.2).sum ≤
      families.length*(k*MeasuredInventorySignature.countBudget T) := by
    simp only [scored,List.map_map,Function.comp_def]
    apply totalFee_le
    intro L listed
    have length := fits L listed
    have bits := Nat.size_le_size length
    have steps : MeasuredInventorySignature.countBudget L.length ≤ MeasuredInventorySignature.countBudget T := by
      unfold MeasuredInventorySignature.countBudget
      exact Nat.mul_le_mul length (by omega)
    exact (keys_spec present L).2.2.trans (Nat.mul_le_mul_left k steps)
  have fromRows (row : Vector Bits k × List C) (stored : row ∈ output.1) :
      row.2 ∈ families ∧ row.1.map value = UniformInventorySignatures.signature present row.2 := by
    have listed := retain_subset rows stored
    rw [rowMap] at listed
    obtain ⟨L,member,rfl⟩ := List.mem_map.mp listed
    exact ⟨member,(keys_spec present L).1⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro L member
    obtain ⟨row,stored,rfl⟩ := List.mem_map.mp member
    exact (fromRows row stored).1
  · intro L listed
    have original : ((keys present L).1,L) ∈ rows := by
      rw [rowMap]
      exact List.mem_map.mpr ⟨L,listed,rfl⟩
    obtain ⟨row,stored,same⟩ := covered _ original
    exact ⟨row.2,List.mem_map.mpr ⟨row,stored,rfl⟩,
      (fromRows row stored).2.symm.trans (same.trans (keys_spec present L).1)⟩
  · change (((output.1.map Prod.snd).map (UniformInventorySignatures.signature present))).Nodup
    simp only [List.map_map,Function.comp_def]
    rw [List.map_congr_left (fun row stored => (fromRows row stored).2.symm)]
    exact distinct
  · change output.2+(scored.map fun row => row.1.2).sum ≤ _
    have scanned : output.2 ≤ families.length*(families.length*(k*(16*(T.size+1))+1)+1) := by
      simpa only [output,rowMap,List.length_map] using scans
    rw [Nat.mul_add]
    omega

end DirectedFlowCutGap.MeasuredInventoryCompression
