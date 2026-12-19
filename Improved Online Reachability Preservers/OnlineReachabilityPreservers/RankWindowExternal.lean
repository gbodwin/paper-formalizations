import OnlineReachabilityPreservers.RankWindowSteps

/-! External routes and common successors of main-row vertices. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankWindows.Plan
variable {g : Plan} {i j : g.I} {x y z u : g.V}

theorem from_main (on : x.val < g.N) (ne : g.main ≠ i) (e : g.Step i y x) :
    ∃ l : Fin g.t, y.val = g.N+g.t+l.val ∧ x.val = g.m+l.val-1 := by
  have h : i.val ≠ 4*g.t := fun h => ne (Fin.ext h.symm)
  rcases shape e with f|f|⟨l,_,f⟩ <;> try omega
  refine ⟨l,?_⟩
  omega

theorem into_mid {l : Fin g.t} (eq : y.val = g.N+g.t+l.val) (e : g.Step i x y) :
    i.val = 2*g.t+l.val ∧ x.val = g.m+l.val := by
  rcases shape e with h|h|⟨k,_,h⟩ <;> unfold N at eq h <;> omega

theorem leaving (on : x.val < g.N) (ne : g.main ≠ i) (e : g.Step i x y) :
    ∃ l : Fin g.t, (x.val = g.a l ∧ y.val = g.N+l.val) ∨
      (x.val = g.m+l.val ∧ y.val = g.N+l.val) ∨
      (x.val = g.m+l.val ∧ y.val = g.N+g.t+l.val) := by
  have h : i.val ≠ 4*g.t := fun h => ne (Fin.ext h.symm)
  rcases shape e with f|f|⟨l,_,f⟩ <;> try omega
  refine ⟨l,?_⟩
  rcases f with f|f|f|f
  · exact .inl f.2
  · exact .inr (.inl f.2)
  · exact .inr (.inr f.2)
  · omega

theorem common (xy : g.Step g.main x y) (pi : g.main ≠ i) (pj : g.main ≠ j)
    (a : g.Step i x z) (b : g.Step j y z) : ∃ l : Fin g.t, x.val = g.a l ∧ y.val = g.m+l.val := by
  obtain ⟨lt,on⟩ := main_step.mp xy
  obtain ⟨l,u⟩ := leaving (lt.trans on) pi a
  obtain ⟨k,v⟩ := leaving on pj b
  have lk : l = k := by omega
  subst k
  have := g.far l
  exact ⟨l,by omega⟩

theorem no_predecessor (xy : g.Step g.main x y) (pi : g.main ≠ i) (pj : g.main ≠ j)
    (a : g.Step i z x) (b : g.Step j z y) : False := by
  obtain ⟨lt,on⟩ := main_step.mp xy
  obtain ⟨l,u⟩ := from_main (lt.trans on) pi a
  obtain ⟨k,v⟩ := from_main on pj b
  omega

theorem returning (on : x.val < g.N) (pj : g.main ≠ j)
    (a : g.Step i y u) (b : g.Step j u x) : x.val + 1 = y.val := by
  obtain ⟨l,eq,e⟩ := from_main on pj b
  have := into_mid eq a
  have := g.far l
  omega

theorem unique_pair (e : g.Step i x y) {z w : g.V} (f : g.Step j z w)
    (sym : (x = z ∧ y = w) ∨ (x = w ∧ y = z)) : i = j := by
  apply Fin.ext
  have align : (x.val = z.val ∧ y.val = w.val) ∨ (x.val = w.val ∧ y.val = z.val) := by
    rcases sym with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  rcases shape e with a|a|⟨l,far,a⟩ <;> rcases shape f with b|b|⟨k,far',b⟩ <;>
    unfold N at a b <;> omega

theorem linear (g : Plan) : ∀ ⦃i j : g.I⦄ ⦃x y : g.V⦄, i ≠ j →
    x ∈ g.rows i → x ∈ g.rows j → y ∈ g.rows i → y ∈ g.rows j → x = y := by
  intro i j x y diff a b c d
  by_contra ne
  rcases listBefore_total a c ne with l|l <;> rcases listBefore_total b d ne with r|r <;>
    exact diff (unique_pair l r (by simp))

end OnlineReachabilityPreservers.RankWindows.Plan
