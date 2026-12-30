import OffLower
set_option autoImplicit false
namespace Bridge.Clean.Offline
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {P V Q W : Type} {E : Edge P V} {F : Edge Q W} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T k : Nat}
variable {G H D : Arcs} {d e : Nat × Nat} {x y z a b : Nat} {l : Arcs}

def Must (H : Arcs) (d e : Nat × Nat) :=
  Connect H d.1 d.2 ∧ ∀ l, Path H d.1 d.2 l → e∈l

def Owns (H D : Arcs) (f : Nat × Nat → Nat × Nat) :=
  ∀ e∈H, f e∈D ∧ Must H (f e) e

def flat : Costs Nat :=
  ⟨fun _ _ => True,fun _ => trivial,fun _ _ => trivial,fun _ _ => .inl trivial,
    fun _ _ _ _ => Iff.rfl⟩

theorem Must.need (a : Must H d e) : Need flat H d e := by
  obtain ⟨⟨_,p'⟩,r⟩ := a
  exact ⟨chooseBest ⟨p',fun _ _ => trivial⟩,fun _ b => r _ b.1.1⟩

variable {f : Nat × Nat → Nat × Nat}

theorem Owns.owned (u : Owns H D f) : Owned flat H D f :=
  fun e m => ⟨(u e m).1,(u e m).2.need⟩

theorem assign (G D : Arcs) :
    ∃ H f, H.Sublist G ∧ Pres G H D ∧ Owns H D f := by
  obtain ⟨_,⟨H,t,k',rfl⟩,min'⟩ := leastSize
    (fun i => ∃ H, H.Sublist G ∧ Pres G H D ∧ H.length=i) G.length
    ⟨G,List.Sublist.refl _,fun _ _ a => a,rfl⟩
  have owners : ∀ e, ∃ d, e∈H → d∈D ∧ Must H d e := by
    intro e
    by_cases i : e∈H
    · apply Classical.byContradiction
      intro bad
      let K := select H (fun x => x≠e)
      have lt : K.length < H.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨e,i,by simp⟩
      apply Nat.not_le_of_lt lt
      refine min' _ ⟨K,sub.trans t,?_,rfl⟩
      intro q j r
      apply Classical.byContradiction
      intro no
      apply bad
      refine ⟨q,fun _ => ⟨j,k' _ j r,?_⟩⟩
      intro u h
      apply Classical.byContradiction
      intro missing
      exact no ⟨u,h.change (fun x m => sel.mpr ⟨h.subset m,fun eq => missing (eq ▸ m)⟩)⟩
    exact ⟨e,fun m => False.elim (i m)⟩
  exact ⟨H,fun e => (owners e).choose,t,k',fun e => (owners e).choose_spec⟩

theorem substitute (p' : Path H a b l) (r : Path H x y G) (no : (x,y)∉G) :
    ∃ u, Path H a b u ∧ (x,y)∉u := by
  induction p' with
  | nil => exact ⟨[],.nil _,by simp⟩
  | @step i j k w m _ ih =>
    obtain ⟨u,h,t⟩ := ih
    by_cases eq : (x,y)=(i,j)
    · cases eq
      exact ⟨_,r.join h,by simp [no,t]⟩
    exact ⟨_,.step m h,by simp only [List.mem_cons,eq,t,or_self,not_false_eq_true]⟩

theorem selfMust (o : Owns H D f) (m : e∈H) : Must H e e := by
  obtain ⟨x,y⟩ := e
  refine ⟨direct m,?_⟩
  intro l p'
  apply Classical.byContradiction
  intro no
  obtain ⟨⟨_,r⟩,g⟩ := (o _ m).2
  obtain ⟨_,h,j⟩ := substitute r p' no
  exact j (g _ h)

/-- Trim upon first arrival at b. -/
theorem firstArrival (p' : Path H a b l) :
    ∃ u, Path H a b u ∧ ∀ i j, (i,b)∈u → (j,b)∈u → i=j := by
  induction p' with
  | nil => exact ⟨[],.nil _,by simp⟩
  | @step x y z w m _ ih =>
    by_cases eq : y=z
    · subst y
      exact ⟨_,.step m (.nil _),by simp⟩
    obtain ⟨u,h,r⟩ := ih
    refine ⟨_,.step m h,fun i j s t => r i j ?_ ?_⟩
    · exact (List.mem_cons.mp s).resolve_left (fun k => eq (Prod.mk.inj k).2.symm)
    exact (List.mem_cons.mp t).resolve_left (fun k => eq (Prod.mk.inj k).2.symm)

theorem incoming (u : Must H (a,b) (x,b)) (v : Must H (a,b) (y,b)) : x=y := by
  obtain ⟨_,w⟩ := u.1
  obtain ⟨_,j,r⟩ := firstArrival w
  exact r x y (u.2 _ j) (v.2 _ j)


def Mutual (H : Arcs) (x y : Nat) := Connect H x y ∧ Connect H y x

theorem roots (H : Arcs) : ∃ R : Nat → Nat, (∀ x, Mutual H x (R x)) ∧
    ∀ x y, Mutual H x y → R x = R y := by
  have t := fun x => leastSize (Mutual H x) x ⟨stay _ _,stay _ _⟩
  let R := fun x => (t x).choose
  have h : ∀ x, Mutual H x (R x) := fun x => (t x).choose_spec.1
  refine ⟨R,h,?_⟩
  intro x y m
  exact Nat.le_antisymm
    ((t x).choose_spec.2 (R y) ⟨m.1.join (h y).1,(h y).2.join m.2⟩)
    ((t y).choose_spec.2 (R x) ⟨m.2.join (h x).1,(h x).2.join m.1⟩)

def Internal (H : Arcs) (e : Nat × Nat) := Connect H e.2 e.1

theorem twoTrees (o : Owns H D f) (j : H.Nodup) (v : Within H (List.range n)) :
    count H (Internal H) ≤ 2*n := by
  obtain ⟨R,r,same⟩ := roots H
  let I := select H (Internal H)
  let L := fun e : Nat × Nat => Must H (e.1,R e.1) e
  have right : ∀ e∈I, ¬L e → Must H (R e.2,e.2) e := by
    rintro ⟨x,y⟩ i no
    obtain ⟨m,u⟩ := sel.mp i
    have k := same x y ⟨direct m,u⟩
    refine ⟨(r y).2,?_⟩
    intro l h
    change Path H (R y) y l at h
    rw [← k] at h
    apply Classical.byContradiction
    intro miss
    apply no
    refine ⟨(r x).1,?_⟩
    intro w a
    exact (List.mem_append.mp ((selfMust o m).2 _ (a.join h))).resolve_right miss
  have nd : I.Nodup := sub.nodup j
  have leftN : count I L ≤ (List.range n).length := by
    apply cardMap (f:=Prod.fst) (sub.nodup nd)
    · exact fun _ m => (v _ (sel.mp (sel.mp m).1).1).1
    rintro ⟨x,y⟩ a ⟨u,w⟩ b eq
    change x=u at eq
    subst u
    exact Prod.ext rfl ((Must.need (sel.mp a).2).one (Must.need (sel.mp b).2))
  have rightN : count I (fun e => ¬L e) ≤ (List.range n).length := by
    apply cardMap (f:=Prod.snd) (sub.nodup nd)
    · exact fun _ m => (v _ (sel.mp (sel.mp m).1).1).2
    rintro ⟨x,y⟩ a ⟨u,w⟩ b eq
    change y=w at eq
    subst w
    exact Prod.ext (incoming (right _ (sel.mp a).1 (sel.mp a).2)
      (right _ (sel.mp b).1 (sel.mp b).2)) rfl
  have := part I L
  rw [List.length_range] at leftN rightN
  change I.length ≤ 2*n
  omega
end Bridge.Clean.Offline
