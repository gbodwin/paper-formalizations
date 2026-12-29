import VFTEmulators.GreedyCover
namespace VFTEmulators.Dual
open Finset
open scoped ENNReal
noncomputable section
variable {V B : Type*} {G H : Graph V} {J : Graph B}
    {W : Sym2 V → ℝ≥0∞} {k f t m n : ℕ} {π : B → V}
    {ρ : Sym2 B → ℕ} {F : Sym2 B → Finset V} {U : Finset V}
    {preH : Sym2 B → Graph V} {p l r : List (Sym2 B)} {e : Sym2 B}
    {x y : B} {c : ℝ≥0∞}

variable [Fintype V] [DecidableEq V] [DecidableEq B]

abbrev ones (V : Type*) : Sym2 V → ℝ≥0∞ := fun _ => 1

theorem candidate_feasible (record : GreedyRecord J π ρ F f k G (ones V) preH)
    (hw : Set.InjOn ρ ↑J) (h : Candidate J π ρ F k (l ++ e :: r))
    (top : ∀ a ∈ l ++ e :: r, ρ a ≤ ρ e)
    {uv : V × V} (ep : endsAt J π (l ++ e :: r) uv) :
    uv ∈ feasible (preH e) (F e) (leftEnd π e) (rightEnd π e) k := by
  have ne := (useful_iff.mp (candidate_useful record hw h top ep)).1
  obtain ⟨x,y,path,rfl⟩ := ep
  obtain ⟨u,v,tl,ee,_,tr⟩ := path.splitAt
  obtain ⟨len,_,_,_,inside,avoid⟩ := h.info
  have em : e ∈ l ++ e :: r := by simp
  have ge := inside e em
  have safe := disjoint_left.mp (avoid e em)
  have ends : π x ∈ support π (l ++ e :: r) ∧ π y ∈ support π (l ++ e :: r) := by
    cases l with
    | nil => exact path.endpoints π
    | cons => exact path.endpoints π
  let c := ones V s(leftEnd π e,rightEnd π e)
  have step : ∀ a ∈ l ++ r, leftEnd π a ∉ F e ∧ rightEnd π a ∉ F e ∧
      cost G (preH e) (undirected (ones V)) (F e) (leftEnd π a) (rightEnd π a) ≤ c := by
    intro a ha
    have m : a ∈ l ++ e :: r := by rcases List.mem_append.mp ha with i|i <;> simp [i]
    have atA := inside a m
    have i := safe (in_support π m).1
    have j := safe (in_support π m).2
    obtain ⟨kept,le⟩ := record.earlier e ge a atA (h.before top hw a ha)
    exact ⟨i,j,(edge _ i j kept).trans ((edge _ i j (record.input_edge _ atA)).trans le)⟩
  have surv : π v ∉ F e := safe (mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr em,
    by rw [ee,parents_pair]; simp⟩)
  have left := tl.price (safe ends.1) (fun a ha => step _ (List.mem_append.mpr (.inl ha)))
  have right := tr.price surv (fun a ha => step _ (List.mem_append.mpr (.inr ha)))
  have leftDist := (hop_lower G (preH e) (F e) (π x) (π u)).trans left
  have rightDist := (hop_lower G (preH e) (F e) (π v) (π y)).trans right
  rw [reverse_cost (w := unitW) (fun _ _ => rfl) (preH e) (π v) (π y)] at rightDist
  simp only [c,ones,mul_one] at leftDist rightDist
  rw [List.length_append,List.length_cons] at len
  apply feasible_iff.mpr
  refine ⟨ne,?_⟩
  rcases Sym2.eq_iff.mp ((orient_eq e).trans ee) with eq|eq
  · refine ⟨true,l.length,r.length,by omega,?_,?_⟩
    · change dist _ _ _ _ (π (orientation e).1) ≤ _; rw [eq.1]; exact leftDist
    change dist _ _ _ _ (π (orientation e).2) ≤ _; rw [eq.2]; exact rightDist
  refine ⟨false,l.length,r.length,by omega,?_,?_⟩
  · change dist _ _ _ _ (π (orientation e).2) ≤ _; rw [eq.2]; exact leftDist
  change dist _ _ _ _ (π (orientation e).1) ≤ _; rw [eq.1]; exact rightDist

end
end VFTEmulators.Dual
