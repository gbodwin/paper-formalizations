import DirectedFlowCutGap.StreamFamilyProgram
import DirectedFlowCutGap.FamilyInputEncoding

/-! The full trace reads the self-delimited family before it requests
any sampling bits. The only emissions are the selected payload. -/
namespace DirectedFlowCutGap.StreamFamilyTrace
open ImmutableReferenceSimulation ImmutableReferenceTerminal BinaryArithmetic
open StreamFamilyProgram (program state initial bounded sampler sampler_slots build)
open EmittedFamilyProgram (chain print_word family family_slots)
open FusedFamilyRejection (result)
open FamilyInputProgram (encode steps)
open PathCostMaterialization (WordList)
open StoredWordFamily (references)

def gas (N : ℕ) := 7*N+8+EmittedFamilyMachine.gas N

theorem sample {xs : List Bits} {tape x : Bits} {h : NaturalHeap} {a : ℕ}
    (table : WordList h a xs)
    (within : xs[value (result xs.length tape).index]? = some x) :
    let got := result xs.length tape
    ∃ t h' u v w r, t ≤ EmittedFamilyMachine.gas (encode xs).length ∧
      NaturalRun program t (state h a 0 a 0 tape 136)
        (got.requests.map Event.request ++ x.map Event.emit) (state h' u v w r got.suffix 207) := by
  obtain ⟨refs,spine,count,contents⟩ := references table
  obtain ⟨r,found,stored⟩ := contents _ _ within
  rw [← count] at found
  obtain ⟨t,ext,u,v,paid,run⟩ := FusedFamilyTrace.trace tape spine found
  rw [count] at paid run
  let rest := (result xs.length tape).suffix
  have core : NaturalRun EmittedFamilyProgram.program t (EmittedFamilyProgram.state h a 0 a 0 tape 102)
      ((result xs.length tape).requests.map Event.request) (EmittedFamilyProgram.state (h++ext) u v a r rest 168) :=
    ReferenceProgramLabels.run family FusedFamilyProgram.program EmittedFamilyProgram.program family_slots run
  obtain ⟨tail,flag,print⟩ := print_word (PackedBooleanConstructor.boolList_extend stored ext) u v a rest
  have width : x.length ≤ (encode xs).length := by
    have bound := StoredFamilyOutput.word_length within
    rw [FamilyInputEncoding.length]
    unfold StoredFamilyPolynomial.size
    omega
  have first := paid.trans (FusedFamilyTrace.fits (FamilyInputEncoding.resources xs).2)
  refine ⟨t+(4*x.length+2),h++ext,tail,v,flag,r,
    Nat.add_le_add first (Nat.add_le_add_right (Nat.mul_le_mul_left 4 width) 2),?_⟩
  exact ReferenceProgramLabels.run sampler EmittedFamilyProgram.program program sampler_slots (chain core print)

set_option maxRecDepth 5000 in
theorem terminal {xs : List Bits} {tape x : Bits}
    (within : xs[value (result xs.length tape).index]? = some x) :
    let s := initial (encode xs++tape)
    let got := result xs.length tape
    ∃ t q out, t ≤ gas (encode xs).length ∧
      Run program t q s ((encode xs++got.requests).map Event.request ++ x.map Event.emit) out ∧
      tick program out = none ∧
      q+(attempt program out).operations ≤ completeBound 208 1 0 t ∧
      out.source = got.suffix := by
  obtain ⟨h,a,table,_,front⟩ := build xs tape
  obtain ⟨t,h',u,v,w,r,paid,core⟩ := sample table within
  have run := chain front core
  rw [← List.append_assoc,← List.map_append] at run
  have stop : tickNatural program (state h' u v w r (result xs.length tape).suffix 207) = none := rfl
  obtain ⟨q,out,actual,_,halt,charge,suffix⟩ := terminating_simulation (bounded _) run stop
  rw [attempt_result] at halt
  exact ⟨steps xs+4+t,q,out,Nat.add_le_add (FamilyInputEncoding.resources xs).1 paid,actual,halt,charge,suffix⟩

end DirectedFlowCutGap.StreamFamilyTrace
