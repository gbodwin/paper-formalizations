import SubsetFT.SpokePath
namespace SubsetFT.ExactSpokes
open Scale Review
variable {n M k : Nat} {d : Bool} {s t i a b v : Fin M} {H : Rel M}

/-- Index i is now specifically the last spine vertex, u₁. -/
def parent (i v : Fin M) : Fin M :=
  ⟨min i.val (v.val-1),by omega⟩

def branch (n : Nat) : Rel M := fun u v =>
  (v.val = u.val+1 ∧ v.val < n) ∨ (u.val+1 = n ∧ n ≤ v.val)

theorem parents (last : i.val+1 = n) (d : Bool) :
    tree (graph n d) (parent i) = branch n := by
  funext u v
  apply propext
  simp only [tree,graph,arc,branch,parent,Fin.ext_iff]
  omega

/-- L974–976. Every vertex has an explicit shortest route. The prefix
to a spine vertex is unique too, even allowing arbitrary backtracking. -/
theorem optimum (hs : s.val = 0) (last : i.val+1 = n) (v : Fin M) (d : Bool) :
    let c := if v.val < n then v.val else price n i
    let L := if v.val < n then trail s v else trail s i ++ [v]
    route (branch n) (weight n) v s L c ∧
    Best (graph n d) (weight n) s v c ∧
    ∀ l, route (graph n d) (weight n) v s l c → l = L := by
  intro c L
  have links : ∀ u z : Fin M, z.val = u.val+1 → z.val ≤ i.val → branch n u z :=
    fun u z e h => .inl ⟨e,by omega⟩
  have path : route (branch n) (weight n) v s L c := by
    unfold c L
    split
    · rename_i hv
      have r := prepend (H := branch n) (n := n) (t := v) hv
        (fun u z e h => links u z e (by omega)) (l := []) (c := 0)
        ⟨rfl,rfl⟩ (a := s) (by omega)
      simpa [hs] using r
    · exact canonical hs (by omega) (by omega) links (.inr ⟨last,by omega⟩)
  have sub : Sub (branch (M:=M) n) (graph n d) := by
    rw [← parents last d];exact fun _ _ e => e.1
  have uniq : ∀ l a, route (graph n d) (weight n) v s l a → a ≤ c →
      c ≤ a ∧ (a = c → l = L) := by
    intro l a r h
    have up : a ≤ price n i := Nat.le_trans h (by unfold c price;split <;> omega)
    have small : Sub (graph (M:=M) n d) (cut (graph n d) (failure n i)) := by
      rw [intact last];exact fun _ _ e => ⟨e,trivial⟩
    have u := rigid (i := i) (by omega) (by omega) small r (by omega)
    unfold c L at *
    split <;> rename_i hv
    · rcases u with y|y
      · exact ⟨by omega,fun eq => y.2.2 (by omega)⟩
      · omega
    · rcases u with y|y
      · omega
      · exact ⟨by omega,fun _ => y.2.2.1⟩
  refine ⟨path,⟨(list_to_walk path).mono sub,?_⟩,fun l r => (uniq l c r (Nat.le_refl _)).2 rfl⟩
  intro a q
  obtain ⟨l,r⟩ := walk_to_list q
  exact Nat.le_of_not_gt (fun bad => Nat.not_le_of_gt bad (uniq l a r (Nat.le_of_lt bad)).1)

theorem shortestTree (hs : s.val = 0) (last : i.val+1 = n) (d : Bool) :
    tree (graph n d) (parent i) = branch n ∧
    Out (graph n d) (branch n) (weight n) s := by
  refine ⟨parents last d,?_,?_⟩
  · rw [← parents last d];exact fun _ _ e => e.1
  intro v c h
  have opt := optimum hs last v d
  rw [h.unique opt.2.1]
  exact list_to_walk opt.1

end SubsetFT.ExactSpokes
