import DirectedFlowCutGap.AddressedCertificateDistances
import DirectedFlowCutGap.PhysicalRefutationMasks

/-! The retained distance recurrence can obtain live adjacency flags from
one reusable addressed graph mask. Reached extensions still use the supplied
weight reader. -/
namespace DirectedFlowCutGap.AddressedGraphRelaxation

open BinaryFractionalWalkOracle
open IntegralNetworkFlow IntegralNetworkFlow.Tabulated

abbrev Reader (n : Nat) := Fin n → Fin n → Bool × Nat

private def scan {n : Nat} (read : Reader n) (cost : Cost n) (u : Fin n) :
    Table n → Option (Candidate n) × Nat
  | [] => (none,1)
  | (v,q)::rest =>
    let earlier := scan read cost u rest
    let flag := read u v
    if flag.1 then
      let candidate := extend cost u v q
      let selected := pick (some candidate.1) earlier.1
      (selected.1,earlier.2+flag.2+candidate.2+selected.2+12)
    else (earlier.1,earlier.2+flag.2+8)

private def atVertex {n : Nat} (read : Reader n) (cost : Cost n) (t u : Fin n) (old : Table n) :
    Option (Candidate n) × Nat :=
  if u=t then (some zero,6) else
    let found := scan read cost u old
    (found.1,found.2+6)

private def pass {n : Nat} (read : Reader n) (cost : Cost n) (t : Fin n) (old : Table n) :
    List (Fin n) → Table n × Nat
  | [] => ([],1)
  | u::rest =>
    let current := atVertex read cost t u old
    let later := pass read cost t old rest
    match current.1 with
    | none => (later.1,current.2+later.2+6)
    | some q => ((u,q)::later.1,current.2+later.2+10)

def rounds {n : Nat} (vs : List (Fin n)) (read : Reader n) (cost : Cost n) (t : Fin n) :
    List (Fin n) → Table n × Nat
  | [] => ([(t,zero)],8)
  | _::rest =>
    let old := rounds vs read cost t rest
    let next := pass read cost t old.1 vs
    (next.1,old.2+next.2+6)

section

variable {n cap : Nat} {A : Adjacency n} {read : Reader n}
  (same : ∀ s t, (read s t).1 = (adjacent A s t).1)
  (paid : ∀ s t, (read s t).2 ≤ (adjacent A s t).2+cap)

include same paid

private theorem scan_refines (cost : Cost n) (u : Fin n) (xs : Table n) :
    (scan read cost u xs).1 = (BinaryFractionalWalkOracle.scan A cost u xs).1 ∧
    (scan read cost u xs).2 ≤ (BinaryFractionalWalkOracle.scan A cost u xs).2 + xs.length*cap := by
  induction xs with
  | nil => simp [scan,BinaryFractionalWalkOracle.scan]
  | cons entry tail ih =>
    obtain ⟨v,q⟩ := entry
    have added := paid u v
    have earlier := ih.2
    simp only [scan,BinaryFractionalWalkOracle.scan,ih.1,same u v,List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> exact ⟨rfl,by omega⟩

private theorem vertex_refines (cost : Cost n) (t u : Fin n) (xs : Table n) :
    (atVertex read cost t u xs).1 = (BinaryFractionalWalkOracle.atVertex A cost t u xs).1 ∧
    (atVertex read cost t u xs).2 ≤ (BinaryFractionalWalkOracle.atVertex A cost t u xs).2 + xs.length*cap := by
  have checked := scan_refines same paid cost u xs
  simp only [atVertex,BinaryFractionalWalkOracle.atVertex,checked.1]
  split
  · exact ⟨rfl,Nat.le_add_right _ _⟩
  · exact ⟨rfl,by have costBound := checked.2; omega⟩

private theorem pass_refines (cost : Cost n) (t : Fin n) (xs : Table n) (vs : List (Fin n)) :
    (pass read cost t xs vs).1 = (BinaryFractionalWalkOracle.pass A cost t xs vs).1 ∧
    (pass read cost t xs vs).2 ≤ (BinaryFractionalWalkOracle.pass A cost t xs vs).2 + vs.length*(xs.length*cap) := by
  induction vs with
  | nil => simp [pass,BinaryFractionalWalkOracle.pass]
  | cons u rest ih =>
    have vertex := vertex_refines same paid cost t u xs
    have first := vertex.2
    have later := ih.2
    simp only [pass,BinaryFractionalWalkOracle.pass,vertex.1,ih.1,List.length_cons,Nat.add_mul,Nat.one_mul]
    cases (BinaryFractionalWalkOracle.atVertex A cost t u xs).1 <;>
      dsimp only <;> exact ⟨rfl,by omega⟩

theorem rounds_refines (vs : List (Fin n)) (cost : Cost n) (t : Fin n) (fuel : List (Fin n)) :
    (rounds vs read cost t fuel).1 = (BinaryFractionalWalkOracle.rounds vs A cost t fuel).1 ∧
    (rounds vs read cost t fuel).2 ≤ (BinaryFractionalWalkOracle.rounds vs A cost t fuel).2 +
      fuel.length*(vs.length*((vs.length+1)*cap)) := by
  induction fuel with
  | nil => simp [rounds,BinaryFractionalWalkOracle.rounds]
  | cons u rest ih =>
    let saved := (BinaryFractionalWalkOracle.rounds vs A cost t rest).1
    have advance := pass_refines same paid cost t saved vs
    have count := BinaryFractionalWalkBounds.rounds_length vs A cost t rest
    have delta := Nat.mul_le_mul_left vs.length (Nat.mul_le_mul_right cap count)
    have earlier := ih.2
    have later := advance.2
    simp only [rounds,BinaryFractionalWalkOracle.rounds,ih.1,List.length_cons,Nat.add_mul,Nat.one_mul]
    dsimp only [saved] at advance later
    rw [advance.1]
    simp only [Nat.add_mul,Nat.one_mul] at earlier later delta
    exact ⟨rfl,by omega⟩

end

def cachedRead {n : Nat} (cache : Vector PhysicalCertificateMaskReads.CachedMask 1) : Reader n :=
  fun s t => PhysicalRefutationMasks.read cache (s,t)

set_option maxHeartbeats 800000 in
theorem cached_rounds_refines {n : Nat} (A : Adjacency n) (source : BinaryArithmetic.Bits)
    (vs : List (Fin n)) (cost : Cost n) (t : Fin n) (fuel : List (Fin n)) :
    let read := cachedRead (n := n) (PhysicalRefutationMasks.prepare A source).1
    (rounds vs read cost t fuel).1 = (BinaryFractionalWalkOracle.rounds vs A cost t fuel).1 ∧
    (rounds vs read cost t fuel).2 ≤ (BinaryFractionalWalkOracle.rounds vs A cost t fuel).2 +
      fuel.length*(vs.length*((vs.length+1)*PhysicalRefutationMasks.readBudget n)) := by
  apply rounds_refines
  · intro s t
    exact (PhysicalRefutationMasks.read_spec A source (s,t)).1
  · intro s t
    exact (PhysicalRefutationMasks.read_spec A source (s,t)).2.trans (Nat.le_add_left _ _)

private def columnFrom {n : Nat} (candidates : Table n × Nat) :
    Vector (Option BinaryRational.Fraction) n × Nat :=
  let reached := Vector.ofFn fun s => lookup s candidates.1
  (reached.map fun r => r.1.map (·.cost),candidates.2 + (∑ s : Fin n, (reached.get s).2) + n + 1)

private def tableFrom {n : Nat} (run : Fin n → Table n × Nat) :
    RationalClippedThresholdDistance.Rows n × Nat :=
  let columns := Vector.ofFn fun t => columnFrom (run t)
  (columns.map Prod.fst,(∑ t : Fin n, (columns.get t).2)+n+1)

private def tableUsing {n : Nat} (read : Reader n) (cost : Cost n) :
    RationalClippedThresholdDistance.Rows n × Nat :=
  let vs := (ResidualSearch.Enumeration.fin n).vertices
  tableFrom fun t => rounds vs read cost t vs

def table {n : Nat} (cache : Vector PhysicalCertificateMaskReads.CachedMask 1) (cost : Cost n) :
    RationalClippedThresholdDistance.Rows n × Nat :=
  tableUsing (cachedRead cache) cost

private theorem columnFrom_refines {n cap : Nat} (new old : Table n × Nat)
    (same : new.1 = old.1) (paid : new.2 ≤ old.2+cap) :
    (columnFrom new).1 = (columnFrom old).1 ∧ (columnFrom new).2 ≤ (columnFrom old).2+cap := by
  simp only [columnFrom,same]
  exact ⟨True.intro,by omega⟩

private theorem tableFrom_refines {n cap : Nat} (new old : Fin n → Table n × Nat)
    (same : ∀ t, (new t).1 = (old t).1) (paid : ∀ t, (new t).2 ≤ (old t).2+cap) :
    (tableFrom new).1 = (tableFrom old).1 ∧ (tableFrom new).2 ≤ (tableFrom old).2+n*cap := by
  have row (t) := columnFrom_refines (new t) (old t) (same t) (paid t)
  constructor
  · have values : (fun t => (columnFrom (new t)).1) = (fun t => (columnFrom (old t)).1) :=
      funext fun t => (row t).1
    simpa only [tableFrom,Vector.map_ofFn,Function.comp_def] using congrArg Vector.ofFn values
  · have fees := Finset.sum_le_sum (s := Finset.univ) (fun t _ => (row t).2)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at fees
    change (∑ t, (columnFrom (new t)).2) ≤ (∑ t, (columnFrom (old t)).2)+n*cap at fees
    simp only [tableFrom,Vector.get_ofFn]
    omega

private theorem tableFrom_old {n : Nat} (A : Adjacency n) (cost : Cost n) :
    (let E := ResidualSearch.Enumeration.fin n
     tableFrom fun t => BinaryFractionalWalkOracle.rounds E.vertices A cost t E.vertices) =
      AddressedCertificateDistances.table A cost := rfl

private theorem tableUsing_refines {n cap : Nat} (A : Adjacency n) (read : Reader n) (cost : Cost n)
    (same : ∀ s t, (read s t).1 = (adjacent A s t).1)
    (paid : ∀ s t, (read s t).2 ≤ (adjacent A s t).2+cap) :
    (tableUsing read cost).1 = (AddressedCertificateDistances.table A cost).1 ∧
    (tableUsing read cost).2 ≤ (AddressedCertificateDistances.table A cost).2 +
      AddressedCertificateDistances.readBudget n cap := by
  let E := ResidualSearch.Enumeration.fin n
  let newer := fun t => rounds E.vertices read cost t E.vertices
  let old := fun t => BinaryFractionalWalkOracle.rounds E.vertices A cost t E.vertices
  have length : E.vertices.length = n := by rw [E.length_eq_card,Fintype.card_fin]
  have value (t : Fin n) : (newer t).1 = (old t).1 :=
    (rounds_refines same paid E.vertices cost t E.vertices).1
  have fee (t : Fin n) : (newer t).2 ≤ (old t).2+n*(n*((n+1)*cap)) := by
    have h : (newer t).2 ≤ (old t).2+E.vertices.length*(E.vertices.length*((E.vertices.length+1)*cap)) :=
      (rounds_refines same paid E.vertices cost t E.vertices).2
    rwa [length] at h
  have prior : tableFrom old = AddressedCertificateDistances.table A cost := tableFrom_old A cost
  unfold tableUsing
  rw [← prior]
  exact tableFrom_refines newer old value fee

theorem table_refines {n : Nat} (A : Adjacency n) (source : BinaryArithmetic.Bits) (cost : Cost n) :
    (table (PhysicalRefutationMasks.prepare A source).1 cost).1 =
      (AddressedCertificateDistances.table A cost).1 ∧
    (table (PhysicalRefutationMasks.prepare A source).1 cost).2 ≤
      (AddressedCertificateDistances.table A cost).2 +
        AddressedCertificateDistances.readBudget n (PhysicalRefutationMasks.readBudget n) := by
  let read := cachedRead (n := n) (PhysicalRefutationMasks.prepare A source).1
  have same (s t : Fin n) : (read s t).1 = (adjacent A s t).1 :=
    (PhysicalRefutationMasks.read_spec A source (s,t)).1
  have paid (s t : Fin n) : (read s t).2 ≤ (adjacent A s t).2+PhysicalRefutationMasks.readBudget n :=
    (PhysicalRefutationMasks.read_spec A source (s,t)).2.trans (Nat.le_add_left _ _)
  exact tableUsing_refines A read cost same paid

end DirectedFlowCutGap.AddressedGraphRelaxation
