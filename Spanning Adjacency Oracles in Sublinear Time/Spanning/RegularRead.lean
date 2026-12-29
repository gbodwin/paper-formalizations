import Spanning.RegularQuery

namespace Spanning.Regular
open RAM PairSet Memory.CPU Color
variable {n : ℕ}

theorem absent (s : Graph (Vertex n)) (e : Edge n) :
    read (table s) e = false ↔ e ∉ s := by
  rw [← Bool.not_eq_true,member]

theorem check_correct (m : Mode) (G : Graph (Vertex n)) (D C : ℕ) (z : Choices n)
    (u v : Vertex n) :
    let c := centers G D C z.1
    let R := build G m c (stream z.2)
    let e := key u v
    (check m (pack m G D C z) u v).val = true ↔
      e ∈ R.edges ∨ (c e.1 ≠ c e.2 ∧ m.key c e.1 e.2 ∉ R.dict ∧ m.key c e.2 e.1 ∉ R.dict) := by
  cases m <;> simp [check,seq_val,pack,key,load,left,combine,(test_key ..).1,
    member,absent,Mode.key,and_assoc]

variable {K : Type} [Field K] [LinearOrder K] [FloorSemiring K]

noncomputable def prepare3 (G : Graph (Vertex n)) (D C : K) (z : Choices n) : Query n :=
  if D^2 ≤ n then none else some (pack .three G ⌈D⌉₊ ⌈C⌉₊ z)

noncomputable def prepare5 (G : Graph (Vertex n)) (D C : K) (z : Choices n) : Query n :=
  if D^3 < n then none else some (pack .five G ⌈D⌉₊ ⌈C⌉₊ z)

def Decodes (m : Mode) (I : Input n) (q : Query n) (H : Graph (Vertex n)) : Prop :=
  ready q ∧ ∀ u v : Vertex n,
    ((ordinary m q I u v).val = true ↔ key u v ∈ H) ∧
    (key u v ∈ I.graph → ((promised m q u v).val = true ↔ key u v ∈ H)) ∧
    (promised m q u v).steps ≤ 15*height n+22 ∧
    (ordinary m q I u v).steps ≤ 15*height n+24

theorem of_ordinary (m : Mode) (I : Input n) (q : Query n) (H : Graph (Vertex n))
    (s : ready q) (a : ∀ u v, (ordinary m q I u v).val = true ↔ key u v ∈ H) :
    Decodes m I q H := by
  refine ⟨s,fun u v => ?_⟩
  have t := time m q I u v
  refine ⟨a u v,fun e => ?_,t.1,by omega⟩
  rw [← a]
  change _ ↔ (I.adj u v && (promised m q u v).val) = true
  simp [Input.adj,e]

theorem direct (m : Mode) (I : Input n) : Decodes m I none I.graph := by
  apply of_ordinary _ _ _ _ (by simp [ready])
  intro u v
  change (I.adj u v && true) = true ↔ _
  simp [Input.adj]

theorem decode_three (I : Input n) (D C : K) (z : Choices n) :
    Decodes .three I (prepare3 I.graph D C z) (result3 I.graph D C z) := by
  unfold prepare3 result3
  split
  · exact direct _ _
  refine of_ordinary _ _ _ _ (prepared .three I.graph ⌈D⌉₊ ⌈C⌉₊ z) ?_
  intro u v
  change (I.adj u v && (check .three (pack .three I.graph ⌈D⌉₊ ⌈C⌉₊ z) u v).val) = true ↔ _
  have h := check_correct .three I.graph ⌈D⌉₊ ⌈C⌉₊ z u v
  dsimp only at h
  simp only [Bool.and_eq_true,Input.adj,decide_eq_true_eq,h,answer3,Finset.mem_filter,Mode.key]

theorem decode_five (I : Input n) (D C : K) (z : Choices n) :
    Decodes .five I (prepare5 I.graph D C z) (result5 I.graph D C z) := by
  unfold prepare5 result5
  split
  · exact direct _ _
  refine of_ordinary _ _ _ _ (prepared .five I.graph ⌈D⌉₊ ⌈C⌉₊ z) ?_
  intro u v
  change (I.adj u v && (check .five (pack .five I.graph ⌈D⌉₊ ⌈C⌉₊ z) u v).val) = true ↔ _
  have h := check_correct .five I.graph ⌈D⌉₊ ⌈C⌉₊ z u v
  dsimp only at h
  simp only [Bool.and_eq_true,Input.adj,decide_eq_true_eq,h,answer5,Finset.mem_filter,Mode.key]

end Spanning.Regular
