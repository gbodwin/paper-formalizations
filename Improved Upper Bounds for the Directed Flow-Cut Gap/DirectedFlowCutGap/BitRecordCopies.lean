import DirectedFlowCutGap.BinaryNaturalView
import DirectedFlowCutGap.DispatchRelocation

/-! Width-sensitive ways to copy natural fields, cells, saved frames and
lists of records. The copy retains the exact logical representation. -/
namespace DirectedFlowCutGap.BitRecordCopies

open DispatchCore DispatchRelocation

def natural (n : Nat) : Nat × Nat :=
  let word := BinaryNaturalView.encode n
  let read := BinaryNaturalView.decode word.1
  (read.1,word.2+read.2)

theorem natural_value (n : Nat) : (natural n).1 = n := by
  simp only [natural,BinaryNaturalView.decode_value,BinaryNaturalView.encode_value]

def naturalBudget (width : Nat) : Nat := 32*(width+1)^2

theorem natural_work {n width : Nat} (fits : n.size ≤ width) :
    (natural n).2 ≤ naturalBudget width := by
  have word : (BinaryNaturalView.encode n).1.length ≤ width := by
    simpa only [BinaryNaturalView.encode_bits,Nat.size_eq_bits_len] using fits
  have paid := (BinaryNaturalView.encode_paid n).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right fits 1) 2))
  have read := (BinaryNaturalView.decode_paid (BinaryNaturalView.encode n).1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right word 1) 2))
  unfold natural naturalBudget
  dsimp only
  omega

def cell : Cell → Cell × Nat
  | .nil => (.nil,1)
  | .flag b => (.flag b,2)
  | .pair a b =>
    let left := natural a
    let right := natural b
    (.pair left.1 right.1,left.2+right.2+3)

theorem cell_value (c : Cell) : (cell c).1 = c := by
  cases c with
  | nil | flag => rfl
  | pair a b => simp only [cell,natural_value]

def cellBudget (width : Nat) : Nat := 2*naturalBudget width+3

theorem cell_work {c : Cell} {space : Nat} (fit : CellRange (space+1) c) :
    (cell c).2 ≤ cellBudget space.size := by
  cases c with
  | nil =>
    change 1 ≤ _
    unfold cellBudget
    omega
  | flag =>
    change 2 ≤ _
    unfold cellBudget
    omega
  | pair a b =>
    have left := natural_work (Nat.size_le_size (Nat.le_of_lt_succ fit.1))
    have right := natural_work (Nat.size_le_size (Nat.le_of_lt_succ fit.2))
    simp only [cell,cellBudget]
    omega

def registers (r : Registers) : Registers × Nat :=
  let a := natural r.a
  let b := natural r.b
  let c := natural r.c
  let d := natural r.d
  (⟨a.1,b.1,c.1,d.1⟩,a.2+b.2+c.2+d.2+4)

theorem registers_value (r : Registers) : (registers r).1 = r := by
  cases r
  simp only [registers,natural_value]

def registersBudget (width : Nat) : Nat := 4*naturalBudget width+4

theorem registers_work {r : Registers} {space : Nat} (fits : RegisterRange (space+1) r) :
    (registers r).2 ≤ registersBudget space.size := by
  have a := natural_work (Nat.size_le_size (Nat.le_of_lt_succ (fits .r0)))
  have b := natural_work (Nat.size_le_size (Nat.le_of_lt_succ (fits .r1)))
  have c := natural_work (Nat.size_le_size (Nat.le_of_lt_succ (fits .r2)))
  have d := natural_work (Nat.size_le_size (Nat.le_of_lt_succ (fits .r3)))
  simp only [Registers.get] at a b c d
  simp only [registers,registersBudget]
  omega

def label {slots : Nat} (i : Fin slots) : Fin slots × Nat :=
  let copied := natural i.val
  (⟨copied.1,by
    change (natural i.val).1 < slots
    rw [natural_value]
    exact i.isLt⟩,copied.2)

theorem label_value {slots : Nat} (i : Fin slots) : (label i).1 = i :=
  Fin.ext (natural_value i.val)

theorem label_work {slots space : Nat} (i : Fin slots) (fits : slots ≤ space) :
    (label i).2 ≤ naturalBudget space.size :=
  natural_work (Nat.size_le_size (i.isLt.le.trans fits))

def frame {slots : Nat} (f : Frame slots) : Frame slots × Nat :=
  let next := label f.continuation
  let roots := registers f.saved
  (⟨next.1,f.destination,roots.1⟩,next.2+roots.2+2)

theorem frame_value {slots : Nat} (f : Frame slots) : (frame f).1 = f := by
  cases f
  simp only [frame,label_value,registers_value]

def frameBudget (width : Nat) : Nat := naturalBudget width+registersBudget width+2

theorem frame_work {slots space : Nat} (f : Frame slots) (control : slots ≤ space)
    (roots : RegisterRange (space+1) f.saved) :
    (frame f).2 ≤ frameBudget space.size :=
  Nat.add_le_add_right (Nat.add_le_add (label_work f.continuation control) (registers_work roots)) 2

def snapshot {A : Type} (copy : A → A × Nat) : List A → List A × Nat
  | [] => ([],1)
  | item::rest =>
    let head := copy item
    let tail := snapshot copy rest
    (head.1::tail.1,head.2+tail.2+2)

theorem snapshot_value {A : Type} (copy : A → A × Nat) (data : List A)
    (exactCopy : ∀ item, (copy item).1 = item) : (snapshot copy data).1 = data := by
  induction data with
  | nil => rfl
  | cons head tail ih => simp only [snapshot,exactCopy,ih]

theorem snapshot_work {A : Type} (copy : A → A × Nat) (data : List A) {work : Nat}
    (each : ∀ item ∈ data, (copy item).2 ≤ work) :
    (snapshot copy data).2 ≤ data.length*(work+2)+1 := by
  induction data with
  | nil => simp only [snapshot,List.length_nil,Nat.zero_mul,Nat.zero_add,Nat.le_refl]
  | cons item rest ih =>
    have first := each item List.mem_cons_self
    have tail := ih (fun record present => each record (List.mem_cons_of_mem _ present))
    simp only [snapshot,List.length_cons,Nat.succ_mul]
    omega

end DirectedFlowCutGap.BitRecordCopies
