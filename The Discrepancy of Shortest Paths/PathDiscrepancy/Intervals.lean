import PathDiscrepancy.Geodesic
/-! Recover the full common interval, in either orientation, from
uniqueness for subpaths. No global choice of a path orientation is made. -/
namespace PathDiscrepancy.Ordered
variable {V : Type*} {p q : List V} {x y : V}

def Ends (c : List V) (x y : V) := c.head? = some x ∧ c.getLast? = some y

theorem bracket (hx : x ∈ q) (hy : y ∈ q) :
    ∃ d, d <:+: q ∧ (Ends d x y ∨ Ends d y x) := by
  obtain ⟨l,t,rfl⟩ := List.append_of_mem hx
  rcases List.mem_append.mp hy with left|right
  · obtain ⟨a,b,rfl⟩ := List.append_of_mem left
    refine ⟨y::(b ++ [x]),⟨a,t,by simp⟩,.inr ⟨rfl,?_⟩⟩
    exact List.getLast?_eq_some_iff.mpr ⟨y::b,rfl⟩
  rcases List.mem_cons.mp right with rfl|tail
  · exact ⟨[y],⟨l,t,by simp⟩,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨a,b,rfl⟩ := List.append_of_mem tail
  refine ⟨x::(a ++ [y]),⟨l,b,by simp⟩,.inl ⟨rfl,?_⟩⟩
  exact List.getLast?_eq_some_iff.mpr ⟨x::a,rfl⟩

variable [DecidableEq V]

theorem frame (p : List V) (S : Finset V) :
    retain S p = [] ∨ ∃ l c r x y, p = l ++ c ++ r ∧ x ∈ S ∧ y ∈ S ∧
      Ends c x y ∧ retain S l = [] ∧ retain S r = [] := by
  induction p with
  | nil => exact .inl rfl
  | cons u t ih =>
    rcases ih with none|⟨l,c,r,x,y,rfl,hx,hy,e,left,right⟩
    · by_cases h : u ∈ S
      · exact .inr ⟨[],[u],t,u,u,rfl,h,h,⟨rfl,rfl⟩,rfl,none⟩
      exact .inl (by simpa [retain,h] using none)
    right
    by_cases h : u ∈ S
    · refine ⟨[],(u::l) ++ c,r,u,y,rfl,h,hy,⟨rfl,?_⟩,rfl,right⟩
      rw [List.getLast?_append_of_ne_nil _ (by rintro rfl; simp [Ends] at e)]
      exact e.2
    exact ⟨u::l,c,r,x,y,rfl,hx,hy,e,by simpa [retain,h] using left,right⟩

def Compatible (p q : List V) :=
  ∀ c d x y, c <:+: p → d <:+: q → Ends c x y → (Ends d x y ∨ Ends d y x) →
    c = d ∨ c = d.reverse

theorem shared (nd : q.Nodup) (matchSeg : Compatible p q) :
    retain q.toFinset p <:+: p ∧
      (retain q.toFinset p = retain p.toFinset q ∨ retain q.toFinset p = (retain p.toFinset q).reverse) := by
  have eq : (retain q.toFinset p).toFinset = (retain p.toFinset q).toFinset := by
    rw [retain_toFinset,retain_toFinset,Finset.inter_comm]
  rcases frame p q.toFinset with none|⟨l,c,r,x,y,he,hx,hy,ends,left,right⟩
  · rw [none] at eq ⊢
    have empty : retain p.toFinset q = [] := by simpa using eq.symm
    simp [empty]
  have pc : c <:+: p := ⟨l,r,he.symm⟩
  obtain ⟨d,dq,ed⟩ := bracket (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
  have same := matchSeg c d x y pc dq ends ed
  have sameSet : c.toFinset = d.toFinset := by rcases same with h|h <;> simp [h]
  have all : retain q.toFinset c = c := by
    apply List.filter_eq_self.mpr
    intro z hz
    apply decide_eq_true
    exact List.mem_toFinset.mpr (dq.subset (List.mem_toFinset.mp (sameSet ▸ List.mem_toFinset.mpr hz)))
  have first : retain q.toFinset p = c := by
    rw [he]
    unfold retain at *
    rw [List.filter_append,List.filter_append,left,right,all]
    simp
  have second : retain p.toFinset q = d := by
    rw [first] at eq
    have zz : retain d.toFinset q = retain p.toFinset q := by
      rw [← sameSet,eq]
      exact retain_sublist nd List.filter_sublist
    exact zz.symm.trans (retain_sublist nd dq.sublist)
  rw [first,second]
  exact ⟨pc,same⟩

end PathDiscrepancy.Ordered
