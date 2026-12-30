import Enclosure
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {k b h : Nat} {q a t : P} {x y z : V}

structure Levels (s : Rows P V) (E : Edge P V) (A : P → P → Prop) (b h : Nat) where
  rank : P → P → Nat
  cell : P → P → V → Nat
  low : ∀ q t x, A q t → joint s q t x → rank q t < h
  small : ∀ q t x, A q t → joint s q t x → cell q t x < b
  separate : ∀ q a t x u v, A q a → A a t → joint s q t x →
    bracket s E q t x u v → cell q t u = cell q t x → cell q t v = cell q t x →
    (∀ y, joint s q a y → E q u y ∧ E q y v) → (∃ y, joint s q a y) → rank q a ≠ rank q t

/-- Height is witnessed by coloring nested intersections on each pivot path.
The palette may be reused on incomparable spans. -/
def Height (s : Rows P V) (E : Edge P V) (A : P → P → Prop) (h : Nat) :=
  ∃ r : P → P → Nat, (∀ q t x, A q t → joint s q t x → r q t < h) ∧
    ∀ q a t, A q a → A a t → inside s E q a t → r q a ≠ r q t

theorem heightLevels (H : Height s E A h) : Nonempty (Levels s E A 1 h) := by
  obtain ⟨r,low,sep⟩ := H
  exact ⟨⟨r,fun _ _ _ => 0,low,fun _ _ _ _ _ => by decide,
    fun q a t _ u v qa at' _ w _ _ e _ => sep q a t qa at' ⟨u,v,w.1,w.2.1,e⟩⟩⟩

abbrev Hit (P V : Type) := (P × V) × (P × V)
def label (w : Hit P V) := (w.1.1,w.2.1)
noncomputable def meets (s : Rows P V) (A : P → P → Prop) :=
  select (collisions s Prod.snd) (fun w => A w.1.1 w.2.1)

theorem info {w : Hit P V} (m : w ∈ meets s A) :
    A w.1.1 w.2.1 ∧ joint s w.1.1 w.2.1 w.1.2 ∧ w.1.2=w.2.2 := by
  obtain ⟨m',a⟩ := sel.mp m
  obtain ⟨m'',e,_⟩ := sel.mp m'
  obtain ⟨p,q⟩ := inSquare.mp m''
  exact ⟨a,⟨p,by unfold inc; rw [e]; exact q⟩,e⟩

theorem hitEq {i j : Hit P V} (m : i ∈ meets s A) (n : j ∈ meets s A)
    (l : label i = label j) (e : i.1.2=j.1.2) : i=j := by
  obtain ⟨a,c⟩ := Prod.mk.inj l
  exact Prod.ext (Prod.ext a e) (Prod.ext c ((info m).2.2.symm.trans (e.trans (info n).2.2)))

theorem bothWays (nd : s.Nodup) (o : Strict A) :
    (collisions s Prod.snd).length ≤ 2*(meets s A).length := by
  let C := collisions s Prod.snd
  let pred := fun w : Hit P V => A w.1.1 w.2.1
  have cost : count C (fun w => ¬ pred w) ≤ (meets s A).length := by
    apply cardMap (f := Prod.swap) (sub.nodup (sub.nodup (sqND nd)))
    · rintro ⟨⟨a,x⟩,⟨t,y⟩⟩ m
      obtain ⟨m',n⟩ := sel.mp m
      obtain ⟨u,e,ne⟩ := sel.mp m'
      obtain ⟨l,r⟩ := inSquare.mp u
      have d : a ≠ t := fun z => ne (Prod.ext z e)
      exact sel.mpr ⟨sel.mpr ⟨inSquare.mpr ⟨r,l⟩,e.symm,Ne.symm ne⟩,
        (o.total a t d).resolve_left n⟩
    intro x _ y _ e; exact congrArg Prod.swap e
  have eq : (meets s A).length + count C (fun w => ¬ pred w) = C.length := part C pred
  change C.length ≤ _
  omega

variable (F : Levels s E A b h)

def middle (i : Hit P V) := ∃ u v, bracket s E i.1.1 i.2.1 i.1.2 u v ∧
    F.cell i.1.1 i.2.1 u = F.cell i.1.1 i.2.1 i.1.2 ∧
    F.cell i.1.1 i.2.1 v = F.cell i.1.1 i.2.1 i.1.2

theorem splitRanks (L : Law E A s k) (hk : 3 ≤ k) {i j : Hit P V}
    (m : i ∈ meets s A) (n : j ∈ meets s A)
    (same : i.1=j.1) (o : A i.2.1 j.2.1) (mj : middle F j) :
    F.rank i.1.1 i.2.1 ≠ F.rank j.1.1 j.2.1 := by
  obtain ⟨qa,ax,_⟩ := info m
  obtain ⟨_,tx,_⟩ := info n
  obtain ⟨u,v,g,l,r⟩ := mj
  rw [same] at qa ax ⊢
  exact F.separate _ _ _ _ u v qa o tx g l r
    (fun _ w => enclose L hk qa o ax tx g w) ⟨_,ax⟩

theorem middleBound (L : Law E A s k) (hk : 3 ≤ k) (nd : s.Nodup) :
    count (meets s A) (middle F) ≤ s.length*h := by
  apply capacity (select (meets s A) (middle F)) Prod.fst s h
  · intro i m
    exact (info (sel.mp m).1).2.1.1
  intro z _
  apply Nat.le_trans _ (Nat.le_of_eq (List.length_range (n := h)))
  apply cardMap (f := fun i => F.rank i.1.1 i.2.1)
    (sub.nodup (sub.nodup (sub.nodup (sub.nodup (sqND nd)))))
  · intro i m
    obtain ⟨o,a,_⟩ := info (sel.mp (sel.mp m).1).1
    exact List.mem_range.mpr (F.low _ _ _ o a)
  intro i m j n e
  obtain ⟨l,p⟩ := sel.mp m
  obtain ⟨r,q⟩ := sel.mp n
  obtain ⟨mi,ai⟩ := sel.mp l
  obtain ⟨mj,aj⟩ := sel.mp r
  have same := p.trans q.symm
  by_cases a : i.2.1 = j.2.1
  · have first := congrArg Prod.fst same
    exact hitEq mi mj (Prod.ext first a) (congrArg Prod.snd same)
  rcases L.ord.total _ _ a with u|u
  · exact False.elim (splitRanks F L hk mi mj same u aj e)
  exact False.elim (splitRanks F L hk mj mi same.symm u ai e.symm)

end Bridge.Clean.Time.Nest
