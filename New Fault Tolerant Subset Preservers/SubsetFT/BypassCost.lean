import SubsetFT.OutBypass
namespace SubsetFT.Outgoing
open Rect Unlabelled Directed
variable {n d m : Nat} {G H : Rel n} {u v r s x t : Fin n} {R S U : Hit.V n}

theorem chain (hs : s.val = 0) (hx : x.val = 1)
    (ht : 2 ≤ t.val) (le : t.val ≤ d) :
    Walk (cut (graph d n) (.vertex x)) (unit n) s t (t.val-1) := by
  suffices ∀ j, ∀ (i : Fin n), i.val = j+2 → i.val ≤ d →
      Walk (cut (graph d n) (.vertex x)) (unit n) s i (j+1) by
    have h := this (t.val-2) t (by omega) le
    rwa [show t.val-2+1 = t.val-1 by omega] at h
  intro j
  induction j with
  | zero =>
    intro i e _
    exact .step .nil ⟨by unfold graph;omega,by omega,by omega⟩
  | succ j ih =>
    intro i e k
    let v : Fin n := ⟨j+2,by omega⟩
    have eq : v.val = j+2 := rfl
    exact .step (ih v rfl (by omega)) ⟨by unfold graph;omega,by omega,by omega⟩

/-- Every surviving walk crosses each level after 2 on its unique chain arc. -/
theorem crossing (hs : s.val = 0) (hx : x.val = 1) (sub : Sub H (graph d n))
    {a} (p : Walk (cut H (.vertex x)) (unit n) s t a) (j : Nat)
    (lo : 2 ≤ j) (hi : j < t.val) :
    ∃ u v, H u v ∧ u.val = j ∧ v.val = j+1 := by
  induction p with
  | nil => omega
  | @step u v _ _ e ih =>
    by_cases l : j < u.val
    · exact ih l
    have g := sub e.1
    have h : u ≠ x := e.2.1
    unfold graph at g
    exact ⟨u,v,e.1,by omega,by omega⟩

theorem required (hs : s.val = 0) (hx : x.val = 1) (ht : t.val = d)
    (hd : 4 ≤ d) (sub : Sub H (graph d n))
    (roots : ∀ r, r ∈ U → r = s ∨ d ≤ r.val)
    (D : Edges n) (allow : ∀ u v, H u v → allOut (graph d n) U u v ∨ (u,v) ∈ D)
    (survive : Reach (cut H (.vertex x)) s t) :
    d-3 ≤ D.length := by
  obtain ⟨_,p⟩ := survive
  have cover : List.range (d-3) ⊆ D.map (fun e => e.1.val - 3) := by
    intro j hj
    have := List.mem_range.mp hj
    obtain ⟨u,v,e,i,k⟩ := crossing hs hx sub p (j+3) (by omega) (by omega)
    have m := (allow u v e).resolve_left (absent hs hx hd roots (by omega) (by omega))
    exact List.mem_map.mpr ⟨(u,v),m,by dsimp;omega⟩
  simpa using List.nodup_range.length_le_of_subset cover

theorem obstruction (hs : s.val = 0) (hx : x.val = 1) (ht : t.val = d)
    (big : (2+R.length)^2*3 + 4 ≤ d) (miss : ∀ u, u ∈ R → d < u.val) :
    ¬Works (graph d n) [s,t] R := by
  rintro ⟨J,out,ok⟩
  have hd : 4 ≤ d := by omega
  have roots : ∀ r, r ∈ [s,t] ++ R → r = s ∨ d ≤ r.val := by
    intro r h
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (e|e)|m
    · exact .inl e
    · exact .inr (by omega)
    exact .inr (Nat.le_of_lt (miss r m))
  obtain ⟨D,l,k⟩ := budget out (fun _ h _ _ b => shortFrom hs hx hd (roots _ h) b)
  have path := chain hs hx (show 2 ≤ t.val by omega) (Nat.le_of_eq ht)
  have cut := (ok.2 (.vertex x) rfl s t (by simp [productPairs]) _).mp ⟨_,path,Nat.le_refl _⟩
  obtain ⟨_,p,_⟩ := cut
  have := required hs hx ht hd ok.1 roots D k ⟨_,p⟩
  change D.length ≤ (2+R.length)^2*3 at l
  omega
end SubsetFT.Outgoing
