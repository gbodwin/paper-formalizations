import LinkEmptyScan
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Empty
open Calibrated
def has (g : Fin n → Fin n → Bool) := (Key.Finish.graph g).any id
theorem hasEq (g : Fin n → Fin n → Bool) : has g ↔ ∃ i j, g i j = true := by
  simp [has,Key.Finish.graph,Edges.matrix,Edges.cells,Key.vs]
theorem positive (h : has g) : 0 < m (pack (graphQ g)) := by
  obtain ⟨i,j,u⟩ := (hasEq g).mp h
  apply div_pos _ (by norm_num)
  apply Finset.sum_pos'
  · intro p _
    unfold pack graphQ
    split <;> norm_num
  · exact ⟨(i,j),Finset.mem_univ _,by simp [pack,graphQ,u]⟩
theorem flat (h : has g = false) : pack (graphQ g) = 0 := by
  have e : ¬ ∃ i j, g i j = true := by rw [←hasEq,h];decide
  funext ⟨i,j⟩
  simp [pack,graphQ,show g i j = false from Bool.eq_false_iff.mpr (fun a => e ⟨i,j,a⟩)]
def test : Box Raw (Bool × Raw) :=
  scan.route (fun (p,u,x) => (x,(p,u))) (fun (a,x) (p,u) => (a,p,u,x))
theorem testT (k κ : ℕ) (ε : ℚ) (g : Fin n → Fin n → Bool) :
    test.Runs (Copy.time (2*(n*n))) (raw k κ ε (graphQ g)) (has g,raw k κ ε (graphQ g)) := by
  let l := Key.Finish.graph g
  have e : l.map bitQ = Compact.matrix (graphQ g) := by
    simp [l,Key.Finish.graph,Edges.matrix,Edges.cells,Key.vs,List.map_flatMap,Compact.matrix,
      Addr.row,Function.comp_def,graphQ,bitQ]
  have h := scanT l
  rw [show l.length=n*n by rw [←List.length_map (f:=bitQ),e,Compact.matrix_len],stream,e] at h
  unfold test
  apply Box.wiring _ _ _ ((n,k,κ),Compact.pack (Orbit.fields n (8*κ) ε)) h <;> rfl
end Empty
end GraphRegularity.Gate.Trial.Handoff
