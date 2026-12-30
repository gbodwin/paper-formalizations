import WeightedUpper
set_option autoImplicit false
namespace Bridge.Clean.Distance.Oracle36
open scoped Classical
open Online Offline Offline.Oracle

variable {R : Type} {s : Scale R} {f : Pair → R} {G H A D l m : Arcs} {C : Costs Nat}
  {d e : Pair} {x y z n p b k : Nat} {r t : Pair → Arcs}
variable {o : Pair → Pair} {S : Arcs}


theorem own (a : Assigned C G A o) (h : Independent C G A)
    (i : d∈A) (w : Min C G d.1 d.2 l) (j : e∈l) : o e=d := by
  obtain ⟨z,⟨m,g⟩,req⟩ := a e (w.1.subset j)
  apply Classical.byContradiction;intro ne
  exact h.2 _ z _ i ne m l g w e (req m g) j

theorem direct (p : Unique C G d l) (i : e∈l) : Unique C G e [e] := by
  obtain ⟨x,y⟩ := e
  obtain ⟨a,b,rfl,g,q⟩ := p.1.1.fromEdge i
  cases q with
  | step z v =>
    have w := Path.step z (Path.nil y)
    have r := p.1.back g (Path.step z v)
    refine ⟨r.front w v,?_⟩
    intro m t
    have k := r.merge w v t
    have alt := p.1.weaken (g.join k.1) (Costs.plus (C.refl _) (k.2 _ r.1))
    exact List.append_cancel_right (as:=m) (bs:=b) (cs:=[(x,y)])
      (List.append_cancel_left (as:=a) (p.2 _ alt))

theorem tailKey (pos : Positive C G) (w : Min C G x y l) (i : d∈l) (j : e∈l)
    (g : d.1=e.1) : d=e := by
  obtain ⟨z,a⟩ := d
  obtain ⟨r,b⟩ := e
  change z=r at g
  subst r
  obtain ⟨u,v,rfl,m,p⟩ := w.1.fromEdge i
  rcases List.mem_append.mp j with h|h
  · obtain ⟨s,t,rfl,q,k⟩ := m.fromEdge h
    have rest : Path G z y ((z,b)::t++(z,a)::v) := k.join p
    have mn : Min C G z y ((z,b)::t++(z,a)::v) :=
      (show Min C G x y (s++((z,b)::t++(z,a)::v)) by rwa [← List.append_assoc]).back q rest
    exact False.elim (mn.noLater pos (z,a) (List.mem_append_right t (.head _)) rfl)
  rcases List.mem_cons.mp h with eq|h
  · exact eq.symm
  exact False.elim ((w.back m p).noLater pos _ h rfl)

def First (o : Pair → Pair) (e : Pair) := e.1=(o e).1

noncomputable def bits (G : Arcs) (o : Pair → Pair) := select G (fun e => ¬ First o e)

theorem capacity (pos : Positive C G) (a : Assigned C G A o) (nd : G.Nodup) :
    G.length≤(bits G o).length+A.length := by
  let J := select G (First o)
  have le : J.length≤A.length := by
    apply cardMap (f:=o) (sub.nodup nd) A (fun e i => (a _ (sel.mp i).1).1)
    intro d i e j eq
    obtain ⟨m,t⟩ := (a d (sel.mp i).1).2.1
    have g := (a e (sel.mp j).1).2
    rw [← eq] at g
    exact tailKey pos t ((a d (sel.mp i).1).2.2 m t) (g.2 m t)
      ((sel.mp i).2.trans ((congrArg Prod.fst eq).trans (sel.mp j).2.symm))
  have bound : G.length≤(bits G o++J).length := by
    apply nd.length_le_of_subset
    intro e i
    by_cases h : First o e
    · exact List.mem_append_right _ (sel.mpr ⟨i,h⟩)
    exact List.mem_append_left _ (sel.mpr ⟨i,h⟩)
  rw [List.length_append] at bound
  omega

noncomputable def redirect (o : Pair → Pair) (S : Arcs) (e : Pair) :=
  if First o e ∨ e∈S then o e else e

theorem auxiliary (a : Assigned C G A o) (h : Independent C G A) (S : Arcs) :
    Assigned C G (A++G) (redirect o S) ∧
    ∀ e∈G, redirect o S e=o e ↔ First o e ∨ e∈S := by
  constructor
  · intro e i
    obtain ⟨j,v⟩ := a _ i
    rw [redirect]
    split
    · exact ⟨List.mem_append_left _ j,v⟩
    obtain ⟨l,p⟩ := h.1 _ j
    have one := direct p (v.2 l p.1)
    refine ⟨List.mem_append_right _ i,⟨_,one.1⟩,fun m q => ?_⟩
    rw [one.2 m q]
    simp
  intro e _
  rw [redirect]
  split
  · exact iff_of_true rfl ‹_›
  next no =>
    exact ⟨fun eq => False.elim (no (.inl (congrArg Prod.fst eq))),fun v => False.elim (no v)⟩

end Bridge.Clean.Distance.Oracle36
