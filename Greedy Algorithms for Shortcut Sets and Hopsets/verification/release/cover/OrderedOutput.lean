import DiscoveryLines
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}

theorem Story.log (s : Story V G f p) : Log p := by
  induction s with
  | empty => constructor <;> simp [Inside,Book.seen,Book.empty]
  | push prev _ e _ ih => exact ih.push prev.bounds e
  | pop _ eq _ ih =>
    have h := pop_perm eq
    constructor
    · exact fun _ m => ih.rooted _ (h.mem_iff.mp m)
    · exact fun _ m => ih.endAt _ (h.mem_iff.mp m)
    · intro a m;rw [h.length_eq];exact ih.early _ (h.mem_iff.mp m)
    · intro a b he
      obtain ⟨u,v,g⟩ := ih.localEdge a b he
      exact ⟨h.mem_iff.mpr u,h.mem_iff.mpr v,g⟩
    intro a ha e
    obtain ⟨xs,w,l⟩ := ih.row a (h.mem_iff.mp ha) e
    exact ⟨xs,w,fun v m => l v (h.mem_iff.mp m)⟩

def Raw (es : List Edge) : Net := fun x y => (x,y)∈es
def arcFor (p : Book) (e : Edge) :=
  if p.owner e.1=p.owner e.2 then [] else [(p.tip (p.owner e.1),p.owner e.2)]

def assembled (p : Book) (es : List Edge) := p.edges ++ es.flatMap (arcFor p)

theorem join_mem {es : List Edge} :
    Raw (assembled p es) x y ↔ Inside p x y ∨
    ∃ u v, (u,v)∈es ∧ p.owner u≠p.owner v ∧ x=p.tip (p.owner u) ∧ y=p.owner v := by
  rw [Raw,assembled,List.mem_append,List.mem_flatMap]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨u,v⟩,h,b⟩
    simp only [arcFor] at b
    split at b
    · contradiction
    exact ⟨u,v,h,by assumption,Prod.mk.inj (List.mem_singleton.mp b)⟩
  rintro ⟨u,v,h,ne,rfl,rfl⟩
  exact ⟨(u,v),h,by simp [arcFor,ne]⟩

def finishAt (p : Book) (x : ℕ) := if x∈p.seen then p.tip (p.owner x) else x

theorem lines_done {es : List Edge} (r : Forest (Raw es))
    (s : Story V (flipNet (Raw es)) r.leaveAt p)
    (nil : p.live=[]) (all : V ⊆ p.past)
    (ends : ∀ x y, (x,y)∈es → x∈V ∧ y∈V) :
    Nonempty (Lines (Raw es) (Raw (assembled p es))) := by
  let rev := makeReverse r s nil all (fun a b g => (ends a b g).2)
  have root (a) (ha : a∈p.seen) : rev.root a=p.owner a := ite_eq_left ha
  have iso (a) (ha : a∉p.seen) : rev.root a=a := ite_eq_right ha
  have member (a) (ha : a∈V) : a∈p.seen := List.mem_append_right _ (all ha)
  suffices Nonempty (OutputLines rev (Raw (assembled p es))) from this.map OutputLines.lines
  refine ⟨⟨finishAt p,p.order,?_,?_,?_,?_⟩⟩
  · intro a
    unfold finishAt;split
    · rename_i m;rw [root _ m,root _ (s.bounds.tip a m),s.log.endAt _ m]
    rfl
  · intro a
    by_cases ha : a∈p.seen
    · rw [root _ ha,finishAt,ite_eq_left ha]
      obtain ⟨l,w,h⟩ := s.log.row _ (s.bounds.owner _ ha) (s.log.rooted _ ha)
      refine ⟨_,w.mono (fun _ _ e => join_mem.mpr (Or.inl e)),fun v eq => ?_⟩
      by_cases hv : v∈p.seen
      · rw [root _ hv] at eq;exact h v hv eq
      rw [iso _ hv] at eq
      exact False.elim (hv (eq.symm ▸ s.bounds.owner _ ha))
    rw [iso _ ha,finishAt,ite_eq_right ha]
    refine ⟨[],.stop _,fun v eq => Or.inr ?_⟩
    by_cases hv : v∈p.seen
    · rw [root _ hv] at eq;exact False.elim (ha (eq ▸ s.bounds.owner _ hv))
    rwa [iso _ hv] at eq
  · intro a b g ne
    obtain ⟨u,v⟩ := ends a b g
    rw [root _ (member _ u),root _ (member _ v)] at ne
    rw [root _ (member _ v),finishAt,ite_eq_left (member _ u)]
    exact join_mem.mpr (Or.inr ⟨a,b,g,ne,rfl,rfl⟩)
  intro a b e
  rcases join_mem.mp e with h|⟨i,j,g,ne,rfl,rfl⟩
  · obtain ⟨u,v,eq,lt⟩ := s.log.localEdge _ _ h
    exact Or.inl ⟨by rw [root _ u,root _ v,eq],lt⟩
  obtain ⟨u,v⟩ := ends i j g
  refine Or.inr ⟨i,j,g,?_,?_,?_⟩
  · rwa [root _ (member _ u),root _ (member _ v)]
  · rw [finishAt,ite_eq_left (member _ u)]
  rw [root _ (member _ v)]

end ShortcutRAM.Components
