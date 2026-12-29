import SubsetFT.SpokeBudget
namespace SubsetFT.ExactSpokes
open Scale Review
variable {n M k : Nat} {d : Bool} {s t i a b v : Fin M} {H : Rel M}

/-- Extend the given suffix by precisely the increasing spine segment. -/
theorem prepend (hi : i.val < n)
    (links : ∀ u v, v.val = u.val+1 → v.val ≤ i.val → H u v)
    {l c} (finish : route H (weight n) t i l c) (ha : a.val ≤ i.val) :
    route H (weight n) t a (trail a i ++ l) (i.val-a.val+c) := by
  generalize eq : i.val-a.val = r
  induction r generalizing a with
  | zero =>
    have := Fin.ext (show a.val = i.val by omega)
    subst a
    simpa [trail] using finish
  | succ r ih =>
    let b : Fin M := ⟨a.val+1,by omega⟩
    have step : b.val = a.val+1 := rfl
    have bound : b.val ≤ i.val := by omega
    have w : weight n a b = 1 := ite_eq_left (by omega)
    rw [next step bound,List.cons_append,route,w]
    exact ⟨links a b step bound,_,ih bound (by omega),by omega⟩

theorem canonical (hs : s.val = 0) (hi : i.val < n) (ht : n ≤ t.val)
    (links : ∀ u v, v.val = u.val+1 → v.val ≤ i.val → H u v) (last : H i t) :
    route H (weight n) t s (trail s i ++ [t]) (price n i) := by
  have r : route H (weight n) t i [t] ((n-i.val)*n^4) := by
    refine ⟨last,0,⟨rfl,rfl⟩,?_⟩
    rw [weight,ite_eq_right (by omega),Nat.min_eq_left (by omega),Nat.add_zero]
  simpa only [hs,Nat.sub_zero,price] using prepend hi links r (a := s) (by omega)

theorem candidate (hs : s.val = 0) (hi : i.val < n) (ht : n ≤ t.val) :
    route (cut (graph n d) (failure n i)) (weight n) t s
      (trail s i ++ [t]) (price n i) := by
  apply canonical hs hi ht
  · intro u v step bound
    exact ⟨.inl ⟨by omega,.inl ⟨step,by omega⟩⟩,clear (by omega) (.inl bound)⟩
  · exact ⟨.inl ⟨hi,.inr ht⟩,clear (by omega) (.inr ht)⟩

/-- L976–980. Exact path, exact integer optimum and uniqueness of
the minimizing list. Positions are reversed, so j = n-i.val is the
positive paper index and the direct exit costs j times n to the fourth. -/
theorem replacement (hs : s.val = 0) (hi : i.val < n) (ht : n ≤ t.val) (d : Bool) :
    let J := cut (graph n d) (failure n i)
    route J (weight n) t s (trail s i ++ [t]) (price n i) ∧
    Best J (weight n) s t (price n i) ∧
    ∀ l c, route J (weight n) t s l c → c ≤ price n i →
      c = price n i ∧ l = trail s i ++ [t] := by
  intro J
  have h : ∀ l c, route J (weight n) t s l c → c ≤ price n i →
      c = price n i ∧ l = trail s i ++ [t] := by
    intro l c r le
    rcases rigid hi (by omega) (d := d) (fun _ _ e => e) r (by omega) with a|a
    · omega
    exact ⟨by omega,a.2.2.1⟩
  have q := candidate (d := d) hs hi ht
  refine ⟨q,⟨list_to_walk q,?_⟩,h⟩
  intro c r
  obtain ⟨l,z⟩ := walk_to_list r
  exact Nat.le_of_not_gt (fun lt => (Nat.ne_of_lt lt) (h l c z (Nat.le_of_lt lt)).1)

theorem forced (hs : s.val = 0) (hi : i.val < n) (ht : n ≤ t.val)
    {P : Rel M} (pr : Preserves (graph n d) H (weight n) P (single d true))
    (demand : P s t) : H i t := by
  obtain ⟨c,q,le⟩ := (pr.2 _ (permitted i) s t demand (price n i)).mp
    ⟨_,(replacement hs hi ht d).2.1.1,Nat.le_refl _⟩
  exact (forceExit hs hi ht (d := d) (fun _ _ e => ⟨pr.1 e.1,e.2⟩) q le).2.1

end SubsetFT.ExactSpokes
