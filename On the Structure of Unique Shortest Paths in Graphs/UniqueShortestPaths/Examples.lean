import UniqueShortestPaths.Shifts
import UniqueShortestPaths.Example
import Mathlib.Data.List.Infix

/-! Finite examples in v3, using exactly the arc-load test of Figure 2 and
the potential test of Figure 8. Letters are numbered from a = 0. -/
noncomputable section
namespace UniqueShortestPaths.Examples
open List
open scoped Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

def tri {n : ℕ} (a b c : Fin n) : Path (Fin n) := .step a (.step b (.last c))
def quad {n : ℕ} (a b c d : Fin n) : Path (Fin n) := .step a (tri b c d)

def four : Fin 6 → Path (Fin 8) :=
  ![tri 0 3 5, tri 1 4 5, tri 1 3 6, tri 2 4 6, tri 2 3 7, tri 0 4 7]

def fourRival : Fin 6 → Path (Fin 8) :=
  ![tri 0 4 5, tri 1 3 5, tri 1 4 6, tri 2 3 6, tri 2 4 7, tri 0 3 7]

theorem four_obstruction : ¬ Strong four := by
  intro h
  have hr : Rival (multiflow four) (multiflow fourRival) := by
    refine ⟨fun i => (fourRival i).nonneg,fun i => ?_,?_⟩
    · fin_cases i <;> simp [multiflow,four,fourRival,tri,Path.target,Path.source]
    · simp [multiflow,Fin.sum_univ_succ,four,fourRival,tri,Path.flow,Path.source]
      module
  have hx := congrFun (congrFun (strong_implies_rigid h _ hr) 0)
    (⟨(0,3),by decide⟩ : Arc (Fin 8))
  simp [multiflow,four,fourRival,tri,Path.flow,Path.source,edge_apply] at hx

def five : Fin 6 → Path (Fin 10) :=
  ![quad 1 3 6 8, quad 2 4 7 9, tri 0 1 4, tri 0 2 3, tri 5 6 9, tri 5 7 8]

def fiveRival : Fin 6 → Path (Fin 10) :=
  ![quad 1 4 7 8, quad 2 3 6 9, tri 0 2 4, tri 0 1 3, tri 5 7 9, tri 5 6 8]

theorem five_obstruction : ¬ Strong five := by
  intro h
  have hr : Rival (multiflow five) (multiflow fiveRival) := by
    refine ⟨fun i => (fiveRival i).nonneg,fun i => ?_,?_⟩
    · fin_cases i <;> simp [multiflow,five,fiveRival,quad,tri,Path.target,Path.source]
    · simp [multiflow,Fin.sum_univ_succ,five,fiveRival,quad,tri,Path.flow,Path.source]
      module
  have hx := congrFun (congrFun (strong_implies_rigid h _ hr) 0)
    (⟨(1,3),by decide⟩ : Arc (Fin 10))
  simp [multiflow,five,fiveRival,quad,tri,Path.flow,Path.source,edge_apply] at hx

def six : Fin 4 → Path (Fin 4) :=
  ![tri 0 2 3, tri 1 3 0, tri 2 0 1, tri 3 1 2]

def sixRival : Fin 4 → Path (Fin 4) :=
  ![tri 0 1 3, tri 1 2 0, tri 2 3 1, tri 3 0 2]

theorem six_obstruction : ¬ Strong six := by
  intro h
  have hr : Rival (multiflow six) (multiflow sixRival) := by
    refine ⟨fun i => (sixRival i).nonneg,fun i => ?_,?_⟩
    · fin_cases i <;> simp [multiflow,six,sixRival,tri,Path.target,Path.source]
    · simp [multiflow,Fin.sum_univ_succ,six,sixRival,tri,Path.flow,Path.source]
      module
  have hx := congrFun (congrFun (strong_implies_rigid h _ hr) 0)
    (⟨(0,2),by decide⟩ : Arc (Fin 4))
  simp [multiflow,six,sixRival,tri,Path.flow,Path.source,edge_apply] at hx

def nine : Fin 4 → Path (Fin 6) :=
  ![tri 2 4 0, tri 3 5 0, tri 1 3 4, tri 1 2 5]

def nineRival : Fin 4 → Path (Fin 6) :=
  ![tri 2 5 0, tri 3 4 0, tri 1 2 4, tri 1 3 5]

theorem nine_obstruction : ¬ Strong nine := by
  intro h
  have hr : Rival (multiflow nine) (multiflow nineRival) := by
    refine ⟨fun i => (nineRival i).nonneg,fun i => ?_,?_⟩
    · fin_cases i <;> simp [multiflow,nine,nineRival,tri,Path.target,Path.source]
    · simp [multiflow,Fin.sum_univ_succ,nine,nineRival,tri,Path.flow,Path.source]
      module
  have hx := congrFun (congrFun (strong_implies_rigid h _ hr) 0)
    (⟨(2,4),by decide⟩ : Arc (Fin 6))
  simp [multiflow,nine,nineRival,tri,Path.flow,Path.source,edge_apply] at hx

def shift : Fin 3 → Path (Fin 6) :=
  ![quad 1 2 3 0, quad 3 4 5 2, quad 5 0 1 4]

def shiftRival : Fin 3 → Path (Fin 6) :=
  ![quad 1 4 5 0, quad 3 0 1 2, quad 5 2 3 4]

theorem shift_obstruction : ¬ Strong shift := by
  intro h
  have hr : Rival (multiflow shift) (multiflow shiftRival) := by
    refine ⟨fun i => (shiftRival i).nonneg,fun i => ?_,?_⟩
    · fin_cases i <;> simp [multiflow,shift,shiftRival,quad,tri,Path.target,Path.source]
    · simp [multiflow,Fin.sum_univ_succ,shift,shiftRival,quad,tri,Path.flow,Path.source]
      module
  have hx := congrFun (congrFun (strong_implies_rigid h _ hr) 0)
    (⟨(1,2),by decide⟩ : Arc (Fin 6))
  simp [multiflow,shift,shiftRival,quad,tri,Path.flow,Path.source,edge_apply] at hx

abbrev V := Fin 6

/-- The potential certificate of Figure 8 specialized to constant arc cost 10. -/
private theorem certified {I : Type} (paths : I → Path V) (arcs : List (V × V))
    (label : I → V → ℕ)
    (check : ∀ j, (paths j).nodes.Nodup ∧
      (∀ x ∈ (paths j).sides, x ∈ arcs) ∧
      (∀ x ∈ arcs, if x ∈ (paths j).sides then
        label j x.2 = 10 + label j x.1 else label j x.2 < 10 + label j x.1)) :
    Strong paths := by
  let E : Set (Arc V) := {e | e.val ∈ arcs}
  let w : Vector V := fun _ => 10
  refine ⟨E,w,fun j => ?_⟩
  obtain ⟨hs,hw,hc⟩ := check j
  have hp : (paths j).Simple := hs
  have walk : (paths j).Walk E := by
    rw [← Path.relabel_id (paths j),Path.walk_sides]
    exact fun x hx => ⟨Path.proper_side (Path.simple_proper hp) x hx,hw x hx⟩
  let d (a : V) : ℝ := label j a
  have aux (q : Path V) (hq : q.Walk E) :
      d q.target ≤ q.cost w + d q.source ∧
      (d q.target = q.cost w + d q.source ↔ ∀ x ∈ q.sides, x ∈ (paths j).sides) := by
    induction q with
    | last => simp [Path.target,Path.source,Path.cost,Path.sides]
    | step a q ih =>
      obtain ⟨⟨hn,he⟩,hq⟩ := (Path.walk_step _ _ _).mp hq
      obtain ⟨hb,ht⟩ := ih hq
      have hz : (Path.step a q).cost w = (10 : ℝ) + q.cost w := by
        simp [Path.cost,edge,hn,dotProduct,Pi.single_apply,w]
      have hh := hc (a,q.source) he
      rw [Path.target,Path.source,hz,Path.sides,List.forall_mem_cons,← ht]
      by_cases hm : (a,q.source) ∈ (paths j).sides
      · rw [ite_eq_left hm] at hh
        have hk : d q.source = (10 : ℝ) + d a := by
          unfold d; exact_mod_cast hh
        exact ⟨by linarith,⟨fun h => ⟨hm,by linarith⟩,fun h => by linarith [h.2]⟩⟩
      · rw [ite_eq_right hm] at hh
        have hk : d q.source < (10 : ℝ) + d a := by
          unfold d; exact_mod_cast hh
        exact ⟨by linarith,⟨fun h => by exfalso; linarith,fun h => (hm h.1).elim⟩⟩
  have he := (aux _ walk).2.mpr fun _ h => h
  refine ⟨walk,fun q hq h₁ h₂ hn => ?_⟩
  obtain ⟨hb,ht⟩ := aux q hq
  have hne : d q.target ≠ q.cost w + d q.source := by
    intro heq
    apply hn
    apply Path.eq_of_uses hp hq.1 h₁ h₂
    intro e ha
    have hs' : e.val ∈ q.sides := by
      by_contra h
      rw [Path.side_flow] at ha
      apply (ne_of_gt ha)
      apply Finset.sum_eq_zero
      intro k _
      exact ite_eq_right (fun he => h (List.mem_iff_get.mpr ⟨k,he⟩))
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp (ht.mp heq _ hs')
    rw [Path.side_flow]
    exact Finset.sum_pos' (fun _ _ => by split <;> simp)
      ⟨k,Finset.mem_univ _,by rw [ite_eq_left hk]; exact zero_lt_one⟩
  have hl := lt_of_le_of_ne hb hne
  rw [h₁,h₂,he] at hl
  exact lt_of_add_lt_add_right hl

def collapse (x : V) : V := if x = 3 then 2 else x

theorem seven :
    (∀ i, (figure true i).relabel collapse = (figure false i).relabel collapse) ∧
      Strong (fun i => (figure false i).relabel collapse) := by
  constructor
  · rintro ⟨_|_,_|_⟩ <;> rfl
  apply certified _ [(0,2),(1,2),(2,4),(2,5)] (fun i =>
    ![if i.1 then 9 else 0,if i.1 then 0 else 9,10,0,
      if i.2 then 19 else 20,if i.2 then 20 else 19])
  decide +kernel

theorem nine_shifts : Shifts (figure false) nine := by
  intro i
  fin_cases i
  · exact ⟨(false,false),1,rfl⟩
  · exact ⟨(false,true),1,rfl⟩
  · exact ⟨(true,false),0,rfl⟩
  · exact ⟨(true,true),0,rfl⟩

def original : Fin 3 → Path V :=
  ![quad 0 1 2 3,quad 2 3 4 5,quad 0 1 4 5]

theorem original_strong : Strong original := by
  apply certified _ [(0,1),(1,2),(2,3),(3,4),(4,5),(1,4)]
    ![![0,10,20,30,19,28],![50,50,0,10,20,30],![0,10,19,28,20,30]]
  decide +kernel

private def intervals (l : List V) := l.tails.flatMap List.inits

private theorem interval_mem {p q : Path V} (h : p.nodes <:+: q.nodes) :
    p.nodes ∈ intervals q.nodes := by
  obtain ⟨t,hp,hq⟩ := infix_iff_prefix_suffix.mp h
  exact List.mem_flatMap.mpr ⟨t,(mem_tails _ _).mpr hq,(mem_inits _ _).mpr hp⟩

private theorem endpoints (p : Path V) :
    p.nodes.head? = some p.source ∧ p.nodes.getLast? = some p.target := by
  induction p with
  | last => simp [Path.nodes,Path.source,Path.target]
  | step a p ih =>
    simp [Path.nodes,Path.source,Path.target,List.getLast?_cons,ih]

theorem shift_consistent : Consistent shift := by
  have ht : ∀ i j, ∀ p ∈ intervals (shift i).nodes, ∀ q ∈ intervals (shift j).nodes,
      p.head? = q.head? → p.getLast? = q.getLast? → p.head? ≠ p.getLast? → p = q := by
    decide +kernel
  intro i j p q hp hq hs ht' hn
  apply Path.nodes_inj
  exact ht i j _ (interval_mem hp) _ (interval_mem hq)
    (by rw [(endpoints p).1,(endpoints q).1,hs])
    (by rw [(endpoints p).2,(endpoints q).2,ht'])
    (by rw [(endpoints p).1,(endpoints p).2]; simpa using hn)

/-- Counterexample to the uncorrected v3 statements. -/
theorem printed_shift_counterexample :
    Acyclic original ∧ Strong original ∧ Shifts original shift ∧
      Consistent shift ∧ ¬ Strong shift := by
  refine ⟨⟨inferInstance,?_⟩,original_strong,?_,shift_consistent,shift_obstruction⟩
  · change ∀ i, (original i).nodes.Pairwise (· < ·)
    decide +kernel
  · intro j
    fin_cases j
    · exact ⟨0,1,rfl⟩
    · exact ⟨1,1,rfl⟩
    · exact ⟨2,3,rfl⟩

end UniqueShortestPaths.Examples
