import DirectedFlowCutGap.IncrementalInventorySignature
import DirectedFlowCutGap.MeasuredInventoryStates
import DirectedFlowCutGap.InventoryKeyTrie

/-! Retain each state's binary count vector alongside its family.
The next round increments these cached words rather than recounting the family. -/
namespace DirectedFlowCutGap.CachedInventoryStates

open BinaryArithmetic (Bits)
open MeasuredInventorySignature (keys keys_spec)
open IncrementalInventorySignature (advance advance_value advance_fee_le)
open MeasuredInventoryCompression (retain retain_subset retain_spec)

abbrev Row (C : Type) (k : Nat) := Vector Bits k × List C

private def pack {C : Type} {k : Nat} (present : C → Fin k → Bool) (family : List C) : Row C k :=
  ((keys present family).1,family)

private def extension {C : Type} {k : Nat} (present : C → Fin k → Bool) (cut : C) (previous : Row C k) :
    Row C k × Nat :=
  let changed := advance present cut previous.1
  ((changed.1,cut::previous.2),changed.2)

private def expand {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C) (previous : List (Row C k)) :
    List (Row C k × Nat) :=
  choices.flatMap fun cut => previous.map (extension present cut)

def states {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C) :
    Nat → List (Row C k) × Nat
  | 0 => ([pack present []],0)
  | t+1 =>
    let previous := states present choices t
    let extensions := expand present choices previous.1
    let kept := retain (extensions.map Prod.fst)
    (kept.1,previous.2+kept.2+(extensions.map Prod.snd).sum)

private theorem expansion_keys {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C)
    (families : List (List C)) :
    (expand present choices (families.map (pack present))).map Prod.fst =
      (MeasuredInventoryStates.extend choices families).map (pack present) := by
  simp only [expand,MeasuredInventoryStates.extend,List.map_flatMap,List.map_map,Function.comp_def]
  congr 1
  funext cut
  apply List.map_congr_left
  intro previous _
  simp only [extension,pack,advance_value]

private theorem retain_repack {C : Type} {k : Nat} (present : C → Fin k → Bool) (families : List (List C)) :
    let rows := (retain (families.map (pack present))).1
    (rows.map Prod.snd).map (pack present) = rows := by
  intro rows
  rw [List.map_map]
  calc
    _ = rows.map id := List.map_congr_left fun row kept => by
      obtain ⟨family,_,rfl⟩ := List.mem_map.mp (retain_subset _ kept)
      rfl
    _ = rows := List.map_id _

theorem states_value {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C) (T : Nat) :
    (states present choices T).1 = ((MeasuredInventoryStates.states present choices T).1).map (pack present) := by
  induction T with
  | zero => rfl
  | succ t ih =>
    let previous := (MeasuredInventoryStates.states present choices t).1
    let extended := MeasuredInventoryStates.extend choices previous
    change (retain ((expand present choices (states present choices t).1).map Prod.fst)).1 =
      ((MeasuredInventoryCompression.compress present extended).1).map (pack present)
    rw [ih,expansion_keys]
    have shape : (MeasuredInventoryCompression.compress present extended).1 =
        (retain (extended.map (pack present))).1.map Prod.snd := by
      simp only [MeasuredInventoryCompression.compress,List.map_map,Function.comp_def]
      rfl
    rw [shape]
    exact (retain_repack present extended).symm

def families {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C) (T : Nat) :
    List (List C) × Nat :=
  let bank := states present choices T
  (bank.1.map Prod.snd,bank.2)

theorem families_value {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C) (T : Nat) :
    (families present choices T).1 = (MeasuredInventoryStates.states present choices T).1 := by
  simp only [families,states_value,List.map_map]
  exact List.map_id _

private theorem sum_fee_le {A : Type} (fee : A → Nat) (items : List A) (B : Nat)
    (bounded : ∀ item ∈ items, fee item ≤ B) : (items.map fee).sum ≤ items.length*B := by
  induction items with
  | nil => simp
  | cons item rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    have head := bounded item List.mem_cons_self
    have tail := ih (fun other member => bounded other (List.mem_cons_of_mem _ member))
    omega

def roundBudget (k inventory T : Nat) : Nat :=
  inventory*(inventory*(k*(16*(T.size+1))+1)+1+k*(32*(T.size+2)+1))

theorem families_steps_le {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C)
    (T : Nat) : (families present choices T).2 ≤ T*roundBudget k (choices.length*T^k) T := by
  have bounded (u : Nat) (fits : u ≤ T) :
      (states present choices u).2 ≤ u*roundBudget k (choices.length*T^k) T := by
    induction u with
    | zero => simp [states]
    | succ u ih =>
      let previous := (MeasuredInventoryStates.states present choices u).1
      let rows := (states present choices u).1
      let extended := expand present choices rows
      let small := choices.length*T^k
      have fitPrevious : u ≤ T := (Nat.le_succ u).trans fits
      have width (family : List C) (member : family ∈ previous) :
          ∀ i : Fin k, (pack present family).1[i.val].length ≤ T.size := by
        have len := ((MeasuredInventoryStates.states_spec present choices u).1 family member).1
        exact fun i => ((keys_spec present family).2.1 i).trans (Nat.size_le_size (len.le.trans fitPrevious))
      have widthExtension (row : Row C k) (member : row ∈ extended.map Prod.fst) :
          ∀ i : Fin k, row.1[i.val].length ≤ T.size := by
        have same : extended.map Prod.fst = (MeasuredInventoryStates.extend choices previous).map (pack present) := by
          change (expand present choices (states present choices u).1).map Prod.fst = _
          rw [states_value,expansion_keys]
        rw [same] at member
        obtain ⟨family,formed,rfl⟩ := List.mem_map.mp member
        obtain ⟨cut,_,mapped⟩ := List.mem_flatMap.mp formed
        obtain ⟨rest,stored,rfl⟩ := List.mem_map.mp mapped
        have len := ((MeasuredInventoryStates.states_spec present choices u).1 rest stored).1
        exact fun i => ((keys_spec present (cut::rest)).2.1 i).trans (Nat.size_le_size (by simpa only [List.length_cons,len] using fits))
      have positive : 1 ≤ T.size := Nat.succ_le_iff.mpr (Nat.size_pos.mpr (by omega))
      have fee (entry : Row C k × Nat) (member : entry ∈ extended) :
          entry.2 ≤ k*(32*(T.size+2)+1) := by
        obtain ⟨cut,_,mapped⟩ := List.mem_flatMap.mp member
        obtain ⟨row,stored,rfl⟩ := List.mem_map.mp mapped
        have same : rows = previous.map (pack present) := states_value present choices u
        rw [same] at stored
        obtain ⟨rest,chosen,rfl⟩ := List.mem_map.mp stored
        exact advance_fee_le present cut (pack present rest).1 (width rest chosen) positive
      have n : extended.length ≤ small := by
        have cards := (MeasuredInventoryStates.states_length_le present choices u).trans (Nat.pow_le_pow_left fits k)
        have built : extended.length = choices.length*previous.length := by
          simp [extended,expand,rows,states_value,previous]
        exact built.le.trans (Nat.mul_le_mul_left _ cards)
      have scanning := (retain_spec (extended.map Prod.fst) widthExtension).2.2
      have packing := sum_fee_le Prod.snd extended _ fee
      have carry := ih fitPrevious
      have localCost : (retain (extended.map Prod.fst)).2+(extended.map Prod.snd).sum ≤
          roundBudget k small T := by
        simp only [List.length_map] at scanning
        unfold roundBudget
        calc
          _ ≤ extended.length*(extended.length*(k*(16*(T.size+1))+1)+1) +
              extended.length*(k*(32*(T.size+2)+1)) := Nat.add_le_add scanning packing
          _ = extended.length*(extended.length*(k*(16*(T.size+1))+1)+1+k*(32*(T.size+2)+1)) := by
            rw [← Nat.mul_add]
          _ ≤ _ := Nat.mul_le_mul n (Nat.add_le_add_right
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ n) 1) _)
      change (retain (extended.map Prod.fst)).2+(extended.map Prod.snd).sum ≤
        roundBudget k (choices.length*T^k) T at localCost
      change (states present choices u).2+(retain (extended.map Prod.fst)).2+(extended.map Prod.snd).sum ≤ _
      rw [Nat.succ_mul]
      omega
  exact bounded T le_rfl

def trieStates {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C) :
    Nat → List (Row C k) × Nat
  | 0 => ([pack present []],0)
  | t+1 =>
    let previous := trieStates present choices t
    let extensions := expand present choices previous.1
    let kept := InventoryKeyTrie.retain (extensions.map Prod.fst)
    (kept.kept,previous.2+kept.work+(extensions.map Prod.snd).sum)

private theorem expansionWidth {C : Type} {k t T : Nat} (present : C → Fin k → Bool) (choices : List C)
    (fits : t+1 ≤ T) (row : Row C k)
    (stored : row ∈ (expand present choices (states present choices t).1).map Prod.fst) :
    ∀ i : Fin k, row.1[i.val].length ≤ T.size := by
  rw [states_value,expansion_keys] at stored
  obtain ⟨family,formed,rfl⟩ := List.mem_map.mp stored
  obtain ⟨cut,_,mapped⟩ := List.mem_flatMap.mp formed
  obtain ⟨rest,source,rfl⟩ := List.mem_map.mp mapped
  have length := ((MeasuredInventoryStates.states_spec present choices t).1 rest source).1
  exact fun i => ((keys_spec present (cut::rest)).2.1 i).trans
    (Nat.size_le_size (by simpa only [List.length_cons,length] using fits))

theorem trieStates_value {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C) (T : Nat) :
    (trieStates present choices T).1 = (states present choices T).1 := by
  induction T with
  | zero => rfl
  | succ t ih =>
    let rows := (expand present choices (states present choices t).1).map Prod.fst
    have canonical (row : Row C k) (stored : row ∈ rows) :
        row.1 = (row.1.map BinaryArithmetic.value).map Nat.bits := by
      change row ∈ (expand present choices (states present choices t).1).map Prod.fst at stored
      rw [states_value,expansion_keys] at stored
      obtain ⟨family,_,rfl⟩ := List.mem_map.mp stored
      simpa only [pack,(keys_spec present family).1] using MeasuredInventorySignature.keys_canonical present family
    change (InventoryKeyTrie.retain ((expand present choices (trieStates present choices t).1).map Prod.fst)).kept =
      (retain rows).1
    rw [ih]
    exact InventoryKeyTrie.retain_value rows (expansionWidth present choices (T := t+1) le_rfl) canonical

def trieFamilies {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C) (T : Nat) :
    List (List C) × Nat :=
  let bank := trieStates present choices T
  (bank.1.map Prod.snd,bank.2)

theorem trieFamilies_value {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C) (T : Nat) :
    (trieFamilies present choices T).1 = (families present choices T).1 := by
  simp only [trieFamilies,families,trieStates_value]

def trieRoundBudget (k inventory T : Nat) : Nat :=
  inventory*(3*k*(2*T.size+1)+2+k*(32*(T.size+2)+1))

theorem trieFamilies_steps_le {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C)
    (T : Nat) : (trieFamilies present choices T).2 ≤ T*trieRoundBudget k (choices.length*T^k) T := by
  have bounded (u : Nat) (fits : u ≤ T) :
      (trieStates present choices u).2 ≤ u*trieRoundBudget k (choices.length*T^k) T := by
    induction u with
    | zero => simp [trieStates]
    | succ u ih =>
      let previous := (MeasuredInventoryStates.states present choices u).1
      let rows := (states present choices u).1
      let extended := expand present choices rows
      have fitPrevious : u ≤ T := (Nat.le_succ u).trans fits
      have positive : 1 ≤ T.size := Nat.succ_le_iff.mpr (Nat.size_pos.mpr (by omega))
      have fee (entry : Row C k × Nat) (member : entry ∈ extended) :
          entry.2 ≤ k*(32*(T.size+2)+1) := by
        obtain ⟨cut,_,mapped⟩ := List.mem_flatMap.mp member
        obtain ⟨row,stored,rfl⟩ := List.mem_map.mp mapped
        have same : rows = previous.map (pack present) := states_value present choices u
        rw [same] at stored
        obtain ⟨rest,chosen,rfl⟩ := List.mem_map.mp stored
        have length := ((MeasuredInventoryStates.states_spec present choices u).1 rest chosen).1
        have fitsWord (i : Fin k) : (pack present rest).1[i.val].length ≤ T.size :=
          ((keys_spec present rest).2.1 i).trans (Nat.size_le_size (length.le.trans fitPrevious))
        exact advance_fee_le present cut (pack present rest).1 fitsWord positive
      have n : extended.length ≤ choices.length*T^k := by
        have cards := (MeasuredInventoryStates.states_length_le present choices u).trans (Nat.pow_le_pow_left fits k)
        have built : extended.length = choices.length*previous.length := by
          simp [extended,expand,rows,states_value,previous]
        exact built.le.trans (Nat.mul_le_mul_left _ cards)
      have appending := InventoryKeyTrie.retain_steps_le (extended.map Prod.fst) (expansionWidth present choices fits)
      have packing := sum_fee_le Prod.snd extended _ fee
      have carry := ih fitPrevious
      have localCost : (InventoryKeyTrie.retain (extended.map Prod.fst)).work+(extended.map Prod.snd).sum ≤
          trieRoundBudget k (choices.length*T^k) T := by
        simp only [List.length_map] at appending
        unfold trieRoundBudget
        rw [Nat.mul_add]
        exact Nat.add_le_add (appending.trans (Nat.mul_le_mul_right _ n))
          (packing.trans (Nat.mul_le_mul_right _ n))
      change (trieStates present choices u).2+
        (InventoryKeyTrie.retain ((expand present choices (trieStates present choices u).1).map Prod.fst)).work+
        ((expand present choices (trieStates present choices u).1).map Prod.snd).sum ≤ _
      rw [trieStates_value,Nat.succ_mul]
      change (trieStates present choices u).2+(InventoryKeyTrie.retain (extended.map Prod.fst)).work+
        (extended.map Prod.snd).sum ≤ _
      omega
  exact bounded T le_rfl

end DirectedFlowCutGap.CachedInventoryStates
