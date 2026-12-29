import UniqueShortestPaths.Rigidity

/-! Figure 2. Vertices a through f are 0 through 5. The second system switches
the intermediate node on all four paths, keeping the total arc load unchanged. -/
noncomputable section
namespace UniqueShortestPaths

def figure (flip : Bool) (i : Bool × Bool) : Path (Fin 6) :=
  .step (if i.1 then 1 else 0) (.step (if (i.1 ^^ i.2 ^^ flip) then 3 else 2)
    (.last (if i.2 then 5 else 4)))

theorem figure_two : ¬ Strong (figure false) := by
  intro h
  have hr : Rival (multiflow (figure false)) (multiflow (figure true)) := by
    refine ⟨fun i => (figure true i).nonneg,fun i => ?_,?_⟩
    · simp [multiflow, figure, Path.source, Path.target]
    · simp [multiflow, Fintype.sum_prod_type, figure, Path.flow, Path.source]
      module
  have he := strong_implies_rigid h _ hr
  have hx := congrFun (congrFun he (false,false)) (⟨(0,2),by decide⟩ : Arc (Fin 6))
  simp [multiflow, figure, Path.flow, Path.source, edge_apply] at hx

end UniqueShortestPaths
