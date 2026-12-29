import SubsetFT.SpokeModel
namespace SubsetFT.ExactSpokes
open Scale Review
variable {n M k : Nat} {d : Bool} {s t i a b v : Fin M} {H : Rel M}

variable {l : List (Fin M)} {c : Nat}

/-- Classify every list within the budget, including nonsimple lists.
Either it stays on the initial segment (and equality forces the exact
spine prefix), or it spends everything on the designated exit.
In particular an undirected route cannot use a leaf as a shortcut. -/
theorem rigid (hi : i.val < n) (ha : a.val ≤ i.val)
    (sub : Sub H (cut (graph n d) (failure n i)))
    (r : route H (weight n) v a l c) (budget : a.val+c ≤ price n i) :
    (v.val ≤ i.val ∧ v.val ≤ a.val+c ∧ (v.val = a.val+c → l = trail a v)) ∨
    (n ≤ v.val ∧ a.val+c = price n i ∧ l = trail a i ++ [v] ∧ H i v) := by
  induction l generalizing a c with
  | nil =>
    rw [route] at r
    obtain ⟨rfl,rfl⟩ := r
    exact .inl ⟨ha,by omega,fun _ => by simp [trail]⟩
  | cons b l ih =>
    rw [route] at r
    obtain ⟨e,bill,q,rfl⟩ := r
    have cutEdge := sub e
    have ed := cutEdge.1
    by_cases hb : b.val < n
    · have left := blocked ha hb cutEdge
      have step : weight n a b = 1 := ite_eq_left (by omega)
      rw [step] at budget ⊢
      have diff : b.val = a.val+1 ∨ a.val = b.val+1 := by
        simp only [graph,arc] at ed
        omega
      rcases ih left q (by omega) with ⟨x,y,z⟩ | ⟨x,y,z,k⟩
      · refine .inl ⟨x,by omega,?_⟩
        intro eq
        rw [next (b := b) (by omega) (by omega),z (by omega)]
      · refine .inr ⟨x,by omega,?_,k⟩
        rw [next (b := b) (by omega) left,z,List.cons_append]
    · have cost : weight n a b = (n-a.val)*n^4 := by
        rw [weight,ite_eq_right (by omega),Nat.min_eq_left (by omega)]
      rw [cost] at budget ⊢
      have same : a = i := by
        by_cases lt : a.val < i.val
        · have := early hi lt;omega
        exact Fin.ext (by omega)
      subst a
      unfold price at budget
      have paid : bill = 0 := by omega
      cases l with
      | nil =>
        have e' : b = v := q.1
        subst v
        exact .inr ⟨by omega,by unfold price;omega,by simp [trail],e⟩
      | cons z l =>
        rw [route] at q
        obtain ⟨h,_,_,p⟩ := q
        have := ((structureOf n M d).2.2.2 _ _ (sub h).1).1
        omega

/-- Walk form usable for subgraphs without a chosen path selector. -/
theorem forceExit (hs : s.val = 0) (hi : i.val < n) (ht : n ≤ t.val)
    (sub : Sub H (cut (graph n d) (failure n i)))
    (q : Walk H (weight n) s t c) (afford : c ≤ price n i) :
    c = price n i ∧ H i t := by
  obtain ⟨l,r⟩ := walk_to_list q
  rcases rigid hi (by omega) sub r (by omega) with a|a
  · omega
  exact ⟨by omega,a.2.2.2⟩

end SubsetFT.ExactSpokes
