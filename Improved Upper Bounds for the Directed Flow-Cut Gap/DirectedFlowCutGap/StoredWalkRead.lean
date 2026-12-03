import DirectedFlowCutGap.BinaryFractionalWalkBounds

/-! A retained-graph walk recurrence with a single read of each inspected
arc. This is the same list order, tie-breaking, and binary arithmetic as
the existing measured walk recurrence. -/
namespace DirectedFlowCutGap.StoredWalkRead

open BinaryFractionalWalkOracle (Adjacency Candidate Cost Table extend pick zero)

variable {n : Nat}

abbrev ReadArc (n : Nat) := Fin n → Fin n → Option BinaryRational.Fraction × Nat

private def scan (read : ReadArc n) (u : Fin n) : Table n → Option (Candidate n) × Nat
  | [] => (none,1)
  | (v,q)::rest =>
    let old := scan read u rest
    let edge := read u v
    match edge.1 with
    | none => (old.1,old.2+edge.2+8)
    | some weight =>
      let added := extend (fun _ => (weight,0)) u v q
      let selected := pick (some added.1) old.1
      (selected.1,old.2+edge.2+added.2+selected.2+12)

private theorem scan_refines (read : ReadArc n) (A : Adjacency n) (cost : Cost n)
    {fee : Nat} (exactArc : ∀ u v, (read u v).1 =
      if (BinaryFractionalWalkOracle.adjacent A u v).1 then some (cost (u,v)).1 else none)
    (readPaid : ∀ u v, (read u v).2 ≤ fee) (u : Fin n) (old : Table n) :
    (scan read u old).1 = (BinaryFractionalWalkOracle.scan A cost u old).1 ∧
      (scan read u old).2 ≤ (BinaryFractionalWalkOracle.scan A cost u old).2+old.length*fee := by
  induction old with
  | nil => exact ⟨rfl,by simp only [scan,BinaryFractionalWalkOracle.scan,List.length_nil,Nat.zero_mul,Nat.add_zero,le_rfl]⟩
  | cons first rest ih =>
    obtain ⟨v,q⟩ := first
    have bound := readPaid u v
    obtain ⟨same,work⟩ := ih
    by_cases actual : (BinaryFractionalWalkOracle.adjacent A u v).1 = true
    · have present : (read u v).1 = some (cost (u,v)).1 := by rw [exactArc,ite_eq_left actual]
      simp only [scan,BinaryFractionalWalkOracle.scan,present,actual,ite_true,same,extend,List.length_cons,
        Nat.add_mul,Nat.one_mul,true_and]
      omega
    · have absent : (read u v).1 = none := by rw [exactArc,ite_eq_right actual]
      simp only [scan,BinaryFractionalWalkOracle.scan,absent,ite_eq_right actual,same,List.length_cons,
        Nat.add_mul,Nat.one_mul,true_and]
      omega

private def atVertex (read : ReadArc n) (t u : Fin n) (old : Table n) : Option (Candidate n) × Nat :=
  if u=t then (some zero,6) else
    let scanned := scan read u old
    (scanned.1,scanned.2+6)

private theorem atVertex_refines (read : ReadArc n) (A : Adjacency n) (cost : Cost n)
    {fee : Nat} (exactArc : ∀ u v, (read u v).1 =
      if (BinaryFractionalWalkOracle.adjacent A u v).1 then some (cost (u,v)).1 else none)
    (readPaid : ∀ u v, (read u v).2 ≤ fee) (t u : Fin n) (old : Table n) :
    (atVertex read t u old).1 = (BinaryFractionalWalkOracle.atVertex A cost t u old).1 ∧
      (atVertex read t u old).2 ≤ (BinaryFractionalWalkOracle.atVertex A cost t u old).2+old.length*fee := by
  unfold atVertex BinaryFractionalWalkOracle.atVertex
  by_cases target : u=t
  · simp only [ite_eq_left target,true_and]
    exact Nat.le_add_right _ _
  · simp only [ite_eq_right target]
    obtain ⟨same,paid⟩ := scan_refines read A cost exactArc readPaid u old
    exact ⟨same,by omega⟩

private def pass (read : ReadArc n) (t : Fin n) (old : Table n) : List (Fin n) → Table n × Nat
  | [] => ([],1)
  | u::rest =>
    let current := atVertex read t u old
    let tail := pass read t old rest
    match current.1 with
    | none => (tail.1,current.2+tail.2+6)
    | some q => ((u,q)::tail.1,current.2+tail.2+10)

private theorem pass_refines (read : ReadArc n) (A : Adjacency n) (cost : Cost n)
    {fee : Nat} (exactArc : ∀ u v, (read u v).1 =
      if (BinaryFractionalWalkOracle.adjacent A u v).1 then some (cost (u,v)).1 else none)
    (readPaid : ∀ u v, (read u v).2 ≤ fee) (t : Fin n) (old : Table n) (vertices : List (Fin n)) :
    (pass read t old vertices).1 = (BinaryFractionalWalkOracle.pass A cost t old vertices).1 ∧
      (pass read t old vertices).2 ≤ (BinaryFractionalWalkOracle.pass A cost t old vertices).2+
        vertices.length*(old.length*fee) := by
  induction vertices with
  | nil => exact ⟨rfl,by simp only [pass,BinaryFractionalWalkOracle.pass,List.length_nil,Nat.zero_mul,Nat.add_zero,le_rfl]⟩
  | cons u rest ih =>
    obtain ⟨tailSame,tailPaid⟩ := ih
    obtain ⟨same,paid⟩ := atVertex_refines read A cost exactArc readPaid t u old
    simp only [pass,BinaryFractionalWalkOracle.pass,same,List.length_cons,Nat.add_mul,Nat.one_mul]
    cases (BinaryFractionalWalkOracle.atVertex A cost t u old).1 with
    | none => exact ⟨tailSame,by dsimp only; omega⟩
    | some q => exact ⟨congrArg (List.cons (u,q)) tailSame,by dsimp only; omega⟩

/-- Every round uses the same reached candidates and order while sourcing
its arc records through the caller's represented storage. -/
def rounds (vertices : List (Fin n)) (read : ReadArc n) (t : Fin n) : List (Fin n) → Table n × Nat
  | [] => ([(t,zero)],8)
  | _::rest =>
    let old := rounds vertices read t rest
    let next := pass read t old.1 vertices
    (next.1,old.2+next.2+6)

theorem rounds_refines (vertices : List (Fin n)) (read : ReadArc n) (A : Adjacency n) (cost : Cost n)
    {fee : Nat} (exactArc : ∀ u v, (read u v).1 =
      if (BinaryFractionalWalkOracle.adjacent A u v).1 then some (cost (u,v)).1 else none)
    (readPaid : ∀ u v, (read u v).2 ≤ fee) (t : Fin n) (fuel : List (Fin n)) :
    (rounds vertices read t fuel).1 = (BinaryFractionalWalkOracle.rounds vertices A cost t fuel).1 ∧
      (rounds vertices read t fuel).2 ≤ (BinaryFractionalWalkOracle.rounds vertices A cost t fuel).2+
        fuel.length*(vertices.length*((vertices.length+1)*fee)) := by
  induction fuel with
  | nil => exact ⟨rfl,by simp only [rounds,BinaryFractionalWalkOracle.rounds,List.length_nil,Nat.zero_mul,Nat.add_zero,le_rfl]⟩
  | cons step rest ih =>
    obtain ⟨same,paid⟩ := ih
    let old := (BinaryFractionalWalkOracle.rounds vertices A cost t rest).1
    obtain ⟨nextSame,nextPaid⟩ := pass_refines read A cost exactArc readPaid t old vertices
    have length : old.length ≤ vertices.length+1 := BinaryFractionalWalkBounds.rounds_length vertices A cost t rest
    have reads : vertices.length*(old.length*fee) ≤ vertices.length*((vertices.length+1)*fee) := by gcongr
    simp only [rounds,BinaryFractionalWalkOracle.rounds,same,List.length_cons]
    constructor
    · exact nextSame
    · let budget := vertices.length*((vertices.length+1)*fee)
      change (rounds vertices read t rest).2+(pass read t old vertices).2+6 ≤
        (BinaryFractionalWalkOracle.rounds vertices A cost t rest).2+
          (BinaryFractionalWalkOracle.pass A cost t old vertices).2+6+(rest.length+1)*budget
      rw [Nat.add_mul rest.length 1 budget,Nat.one_mul]
      have indexed : (pass read t old vertices).2 ≤ (BinaryFractionalWalkOracle.pass A cost t old vertices).2+budget :=
        nextPaid.trans (Nat.add_le_add_left reads _)
      change _ ≤ (BinaryFractionalWalkOracle.rounds vertices A cost t rest).2+rest.length*budget at paid
      omega

end DirectedFlowCutGap.StoredWalkRead
