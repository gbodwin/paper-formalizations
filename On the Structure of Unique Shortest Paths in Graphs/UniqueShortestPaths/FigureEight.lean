import UniqueShortestPaths.Match
import UniqueShortestPaths.UndirectedFlow

/-! Corollary 1.16. Read the colored squares of Figure 8, cutting at
the marked sides. Number a through l from 0 through 11. The other
six squares give the undirected flow comparison. The integer labels
below check all choices of direction with two transposed hosts. -/
noncomputable section
namespace UniqueShortestPaths.FigureEight
abbrev V := Fin 12

def word (a b c d : V) : Path V := .step a (.step b (.step c (.last d)))

def colorful : Fin 6 → Path V := ![word 0 1 4 7,
  word 10 11 3 0,
  word 8 11 6 7,
  word 10 9 4 5,
  word 2 3 6 5,
  word 2 1 9 8]

def gray : Fin 6 → Path V := ![word 0 3 6 7,
  word 10 9 1 0,
  word 8 9 4 7,
  word 10 11 6 5,
  word 2 1 4 5,
  word 2 3 11 8]

theorem impossible : ¬ UndirectedStrong colorful := by
  intro h
  have hu := rigid_to_undirected (strong_implies_rigid ((corollary_1_15 _).mp h))
  have hr : URival (multiflow colorful) (multiflow gray) := by
    refine ⟨fun i => (gray i).nonneg,fun i => ?_,?_⟩
    · fin_cases i <;> simp [multiflow,colorful,gray,word,Path.target,Path.source]
    · simp [multiflow,Fin.sum_univ_succ,colorful,gray,word,Path.flow,Path.source,und_eq]
      module
  have hx := congrFun (congrFun (hu _ hr) 0) (⟨(0,1),by decide⟩ : Arc V)
  simp [multiflow,colorful,gray,word,Path.source,Path.flow,edge_apply] at hx

def paths : Fin 11 → Path V := ![word 0 1 4 7,
  word 10 11 3 0,
  word 8 11 6 7,
  word 10 9 4 5,
  word 2 3 6 5,
  word 2 1 9 8,
  word 0 3 11 10,
  word 7 6 11 8,
  word 5 4 9 10,
  word 5 6 3 2,
  word 8 9 1 2]

def arcs : List (V × V) := (List.ofFn paths).flatMap Path.sides
def weight (e : V × V) : ℕ :=
  match e.1.val, e.2.val with
  | 10, 11 => 39
  | 11, 3 => 36
  | 6, 7 => 33
  | 4, 5 => 33
  | 2, 1 => 33
  | 0, 3 => 33
  | 6, 11 => 39
  | 11, 8 => 39
  | 9, 10 => 39
  | 5, 6 => 36
  | 3, 2 => 39
  | 8, 9 => 39
  | _, _ => 30

def label : Fin 11 → V → ℕ := ![
  ![0,30,59,32,60,90,61,90,88,59,90,61],
  ![105,58,87,75,58,90,68,87,58,29,0,39],
  ![94,67,96,65,67,89,60,93,0,38,59,30],
  ![102,59,88,73,60,93,67,89,59,30,0,38],
  ![59,32,0,30,61,90,60,90,90,61,88,59],
  ![58,33,0,29,62,87,58,90,93,63,87,58],
  ![0,29,58,33,58,90,62,87,87,58,93,63],
  ![88,117,97,59,88,59,30,0,108,117,98,69],
  ![93,89,102,64,30,0,35,59,89,60,99,73],
  ![95,87,105,66,29,0,36,58,87,58,96,74],
  ![93,69,99,64,68,87,58,90,0,39,58,29]]

def E : Set (Arc V) := {e | e.val ∈ arcs}
def w : Vector V := fun e => weight e.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem check : ∀ j : Fin 11, (paths j).nodes.Nodup ∧
    (∀ x ∈ (paths j).sides, x ∈ arcs) ∧
    (∀ x ∈ arcs, if x ∈ (paths j).sides then
      label j x.2 = weight x + label j x.1 else label j x.2 < weight x + label j x.1) := by
  decide +kernel

theorem feasible (j : Fin 11) : (paths j).Optimal E w := by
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
      have hz : (Path.step a q).cost w = (weight (a,q.source) : ℝ) + q.cost w := by
        simp [Path.cost,edge,hn,dotProduct,Pi.single_apply,w]
      have hh := hc (a,q.source) he
      rw [Path.target,Path.source,hz,Path.sides,List.forall_mem_cons,← ht]
      by_cases hm : (a,q.source) ∈ (paths j).sides
      · rw [ite_eq_left hm] at hh
        have hk : d q.source = (weight (a,q.source) : ℝ) + d a := by
          unfold d; exact_mod_cast hh
        exact ⟨by linarith,⟨fun h => ⟨hm,by linarith⟩,fun h => by linarith [h.2]⟩⟩
      · rw [ite_eq_right hm] at hh
        have hk : d q.source < (weight (a,q.source) : ℝ) + d a := by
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

def back : Set (Arc V) := {e | revArc e ∈ E}

theorem backward (j : Fin 11) : (paths j).reverse.Optimal back (rev w) := by
  have hp := feasible j
  refine ⟨⟨(Path.proper_reverse _).mpr hp.1.1,fun e h => hp.1.2 (revArc e)
    (by rw [Path.flow_reverse] at h; exact h)⟩,fun q hq hs ht hn => ?_⟩
  have hr : q.reverse.Walk E := by
    refine ⟨(Path.proper_reverse _).mpr hq.1,fun e h => ?_⟩
    rw [Path.flow_reverse] at h
    exact hq.2 (revArc e) h
  have hl := hp.2 q.reverse hr (by simpa using ht) (by simpa using hs)
    (fun h => hn (by rw [← h,Path.reverse_reverse]))
  rw [Path.cost_flow,Path.flow_reverse,rev_dot,rev_rev,Path.cost_flow]
  rw [Path.cost_flow,Path.cost_flow,Path.flow_reverse,rev_dot] at hl
  exact hl

theorem oriented (Q : Fin 6 → Path V)
    (h : ∀ i, Q i = colorful i ∨ Q i = (colorful i).reverse) : Strong Q := by
  cases h 0 with
  | inl h₀ =>
    refine ⟨E,w,fun i => ?_⟩
    fin_cases i
    · erw [h₀]; exact feasible 0
    · rcases h 1 with he|he <;> erw [he]
      · exact feasible 1
      · exact feasible 6
    · rcases h 2 with he|he <;> erw [he]
      · exact feasible 2
      · exact feasible 7
    · rcases h 3 with he|he <;> erw [he]
      · exact feasible 3
      · exact feasible 8
    · rcases h 4 with he|he <;> erw [he]
      · exact feasible 4
      · exact feasible 9
    · rcases h 5 with he|he <;> erw [he]
      · exact feasible 5
      · exact feasible 10
  | inr h₀ =>
    refine ⟨back,rev w,fun i => ?_⟩
    fin_cases i
    · erw [h₀]; exact backward 0
    · rcases h 1 with he|he <;> erw [he]
      · exact backward 6
      · exact backward 1
    · rcases h 2 with he|he <;> erw [he]
      · exact backward 7
      · exact backward 2
    · rcases h 3 with he|he <;> erw [he]
      · exact backward 8
      · exact backward 3
    · rcases h 4 with he|he <;> erw [he]
      · exact backward 9
      · exact backward 4
    · rcases h 5 with he|he <;> erw [he]
      · exact backward 10
      · exact backward 5

theorem corollary_1_16 : ∃ P : Fin 6 → Path (Fin 12), ¬ UndirectedStrong P ∧
    ∀ Q : Fin 6 → Path (Fin 12), (∀ i, Q i = P i ∨ Q i = (P i).reverse) → Strong Q :=
  ⟨colorful, impossible, oriented⟩

end UniqueShortestPaths.FigureEight
