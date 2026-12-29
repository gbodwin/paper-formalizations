import Better.Scan
namespace Better.Matrix
open Delete Finset
variable {n : ℕ} {A B : Edges (Fin n)} {M N : Array Bool}

theorem profile_iff (h : Models M A) (g : Models N B) (x y : Fin n) :
    (scan M x y n).profile = (scan N x y n).profile ↔ (graph B).edist x y = (graph A).edist x y := by
  rw [(scan_sound h x y n).profile,(scan_sound g x y n).profile,List.map_inj_left]
  simp only [List.mem_range,decide_eq_decide,front_iff]
  have via {U W : SimpleGraph (Fin n)}
      (eq : ∀ i < n+1, U.edist x y ≤ i → W.edist x y ≤ i) : W.edist x y ≤ U.edist x y := by
    by_cases hr : U.Reachable x y
    · obtain ⟨k,hk,le⟩ := ENat.le_natCast_iff.mp (Balls.component_bound hr)
      rw [Fintype.card_fin] at le
      rw [hk]
      exact eq _ (Nat.lt_succ_of_le le) hk.le
    rw [SimpleGraph.edist_eq_top_of_not_reachable hr]
    exact le_top
  constructor
  · intro eq
    exact le_antisymm (via fun i hi => (eq i hi).mp) (via fun i hi => (eq i hi).mpr)
  intro eq i _
  rw [eq]

/-- Compute the truth value and charge the length of exactly the two logs
from which this decision was obtained. -/
def comparePair (M N : Array Bool) (p : Arc n) : Bool × ℕ :=
  let a := scan M p.1 p.2 n
  let b := scan N p.1 p.2 n
  (decide (a.profile = b.profile),a.trace.length+b.trace.length)

def trial (M N : Array Bool) (ps : List (Arc n)) : Bool × ℕ :=
  let results := ps.map (comparePair M N)
  (results.all Prod.fst, (results.map Prod.snd).sum)

theorem trial_exact (h : Models M A) (g : Models N B) (ps : List (Arc n)) :
    (trial M N ps).1 = true ↔ exactOn A B ps.toFinset := by
  simp only [trial,List.all_eq_true,List.mem_map,comparePair,exactOn,List.mem_toFinset]
  constructor
  · intro ok p hp
    exact (profile_iff h g p.1 p.2).mp (of_decide_eq_true (ok _ ⟨p,hp,rfl⟩))
  rintro ok _ ⟨p,hp,rfl⟩
  exact decide_eq_true ((profile_iff h g _ _).mpr (ok _ hp))

theorem trial_refines (h : Models M A) (g : Models N B) (sub : B ⊆ A) (ps : List (Arc n)) :
    (trial M N ps).1 = passes A B ps.toFinset := by
  apply Bool.eq_iff_iff.mpr
  rw [trial_exact h g,passes_iff sub]

theorem trial_reads (h : Models M A) (g : Models N B) (ps : List (Arc n)) :
    (trial M N ps).2 ≤ ps.length*(2*n^2) := by
  let l := (ps.map (comparePair M N)).map Prod.snd
  have bound : ∀ x ∈ l, x ≤ 2*n^2 := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
    rw [two_mul]
    exact Nat.add_le_add (scan_bound h p.1 p.2 n) (scan_bound g p.1 p.2 n)
  have c := List.sum_le_length_nsmul l (2*n^2) bound
  rw [smul_eq_mul] at c
  simpa only [l,trial,List.length_map] using c

/-- A failed trial restores the previous array. Every trial attempts two writes. -/
structure Execution where
  table : Array Bool
  decisions : List Bool
  reads : ℕ
  writes : ℕ

def step (ref : Array Bool) (ps : List (Arc n)) (st : Execution) (e : Arc n) : Execution :=
  let candidate := patch st.table e false
  let ans := trial ref candidate ps
  ⟨if ans.1 then candidate else st.table, st.decisions ++ [ans.1],
    st.reads + ans.2, st.writes + 2⟩

def steps (ref : Array Bool) (ps : List (Arc n)) (st : Execution) (es : List (Arc n)) :=
  es.foldl (step ref ps) st

theorem step_spec {st : Execution} (h : Models M A) (g : Models st.table B)
    (sub : B ⊆ A) (ps : List (Arc n)) (e : Arc n) :
    let C := B.erase (und e)
    let test := passes A C ps.toFinset
    let out := step M ps st e
    Models out.table (if test then C else B) ∧
    out.decisions = st.decisions ++ [test] ∧
    out.reads ≤ st.reads + ps.length*(2*n^2) ∧ out.writes = st.writes + 2 := by
  have gc := dropEdge g e
  have ok := trial_refines h gc ((erase_subset _ _).trans sub) ps
  refine ⟨?_,?_,Nat.add_le_add_left (trial_reads h gc ps) _,rfl⟩
  · simp only [step,ok]
    split
    · exact gc
    exact g
  simp only [step,ok]

theorem steps_spec {st : Execution} (h : Models M A) (g : Models st.table B)
    (sub : B ⊆ A) (ps es : List (Arc n)) :
    let out := steps M ps st es
    Models out.table (sweep A ps.toFinset B (es.map und)) ∧
    out.decisions.length = st.decisions.length + es.length ∧
    out.reads ≤ st.reads + es.length*(ps.length*(2*n^2)) ∧
    out.writes = st.writes + 2*es.length := by
  induction es generalizing st B with
  | nil => simpa [steps,sweep] using g
  | cons e es ih =>
    obtain ⟨gc,log,reads,writes⟩ := step_spec h g sub ps e
    have ss : (if passes A (B.erase (und e)) ps.toFinset then B.erase (und e) else B) ⊆ A := by
      split
      · exact (erase_subset _ _).trans sub
      exact sub
    obtain ⟨model,len,cost,upd⟩ := ih gc ss
    refine ⟨model,?_,?_,?_⟩
    · rw [log,List.length_append,List.length_singleton] at len
      change (steps M ps (step M ps st e) es).decisions.length = _
      rw [len,List.length_cons]
      omega
    · apply cost.trans
      rw [List.length_cons,Nat.succ_mul es.length]
      omega
    change (steps M ps (step M ps st e) es).writes = _
    rw [upd,writes,List.length_cons]
    omega
end Better.Matrix
