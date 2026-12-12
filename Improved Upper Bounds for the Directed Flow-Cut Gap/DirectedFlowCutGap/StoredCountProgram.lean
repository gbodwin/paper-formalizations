import DirectedFlowCutGap.StoredCountCost

/-! One 48-slot program counts the family, then counts the digits of
that result. Registers 1 and 3 contain the bound and rejection fuel. -/
namespace DirectedFlowCutGap.StoredCountProgram
open ImmutableReferenceSimulation BinaryArithmetic
open BooleanTableRead (BoolList)
open StoredFamilyProgram (Spine)
open BinarySizeProgram (state lengthLabel length_slots child_return)
open StoredCountCost (canonical)

def program : Program 48 := fun pc => match pc.val with
  | 42 => .call 29 43 .r1
  | 43 => .move .r0 .r1 44
  | 44 => .call 29 45 .r3
  | _ => BinarySizeProgram.program pc

theorem agree (pc : Fin 48) (live : BinarySizeProgram.program pc ≠ .halt) :
    program pc = BinarySizeProgram.program pc := by
  unfold program
  split
  all_goals first | rfl | (exfalso; apply live; unfold BinarySizeProgram.program; simp_all)

theorem child {s t : NaturalState 48} {k : ℕ} {events : List Event}
    (run : NaturalRun BinarySizeProgram.program k s events t) :
    NaturalRun program k s events t := by
  induction run with
  | done s => exact .done s
  | @step s u r t events step _ ih =>
    have live : BinarySizeProgram.program s.pc ≠ .halt := by
      intro dead
      simp [tickNatural,dead] at step
    have eq : tickNatural program s = tickNatural BinarySizeProgram.program s := by
      unfold tickNatural
      rw [agree _ live]
    exact .step (eq.trans step) ih

theorem join {s u v : NaturalState 48} {t k : ℕ}
    (h : NaturalRun program t s [] u) (g : NaturalRun program k u [] v) :
    NaturalRun program (t+k) s [] v := by
  have append {s u v : NaturalState 48} {t k : ℕ} {ev ev' : List Event}
      (left : NaturalRun program t s ev u) (right : NaturalRun program k u ev' v) :
      NaturalRun program (t+k) s (ev++ev') v := by
    induction left with
    | done s => simpa using right
    | step step _ ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.append_assoc]
        using NaturalRun.step step (ih right)
  exact append h g

theorem count_call {xs : List ℕ} {heap : NaturalHeap} {a : ℕ}
    (input : Spine heap a xs) (b c d : ℕ) (source : Bits) :
    ∃ ext root, ext.length = 1+BinaryLengthProgram.scanCells xs.length [] ∧
      NaturalRun program (BinaryLengthProgram.scanSteps xs.length []+2)
        (state heap heap.length a b c d [⟨43,.r1,⟨a,b,c,d⟩⟩] source 29) []
        (state (heap++ext) (heap++ext).length a root c d [] source 43) ∧
      BoolList (heap++ext) root xs.length.bits := by
  obtain ⟨out,core,rep,_,_,⟨ext,he,len⟩,dense,frames,src,hpc,_⟩ := StoredCountScan.count_rows
    (BinaryLengthProgram.state heap heap.length a b c d source 16) rfl rfl input rfl
  have lift := child_return lengthLabel BinaryLengthProgram.program length_slots core rfl frames
    .r1 .r1 ⟨a,b,c,d⟩ 43 [] (by rw [hpc];rfl)
  rw [show (1+BinaryLengthProgram.scanSteps xs.length [])+1=BinaryLengthProgram.scanSteps xs.length []+2 by omega] at lift
  refine ⟨ext,out.registers.b,len,child ?_,?_⟩
  · simpa [BinaryLengthProgram.state,lengthLabel,state,Registers.get,Registers.set,dense,he,src] using lift
  · simpa only [he,BinaryLengthProgram.state,canonical] using rep

theorem fuel_call {heap : NaturalHeap} {p n : ℕ} (input : BoolList heap p n.bits)
    (c d : ℕ) (source : Bits) :
    ∃ ext root, ext.length = 1+BinaryLengthProgram.scanCells n.size [] ∧
      NaturalRun program (BinaryLengthProgram.scanSteps n.size []+2)
        (state heap heap.length p p c d [⟨45,.r3,⟨p,p,c,d⟩⟩] source 29) []
        (state (heap++ext) (heap++ext).length p p c root [] source 45) ∧
      BoolList (heap++ext) root n.size.bits := by
  obtain ⟨ext,root,len,run,stored⟩ := BinarySizeProgram.length_call input heap.length p c d rfl
    ⟨p,p,c,d⟩ 45 [] source
  rw [← BinarySizeProgram.countWord_exact,canonical,Nat.size_eq_bits_len] at stored
  rw [Nat.size_eq_bits_len] at len run
  exact ⟨ext,root,len,child (by simpa only [List.length_append] using run),stored⟩

end DirectedFlowCutGap.StoredCountProgram
