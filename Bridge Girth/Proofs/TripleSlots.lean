import Across
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest
open Dye
variable {P V X Y : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r : P} {x y : V}

def crossList (l : List X) (m : List Y) := l.flatMap (fun x => m.map (fun y => (x,y)))
theorem crossND {l : List X} {m : List Y} (n : l.Nodup) (d : m.Nodup) :
    (crossList l m).Nodup := by
  unfold crossList
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp n
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨mapDistinct d (fun _ _ _ _ e => (Prod.mk.inj e).2),ih hl,?_⟩
    rintro ⟨u,v⟩ mem c hc eq
    subst c
    simp at mem hc
    exact hx (mem.2 ▸ hc.1)

theorem crossSum (l : List X) (m : List Y) (f : X → Y → Nat) :
    total l (fun x => total m (f x)) = total (crossList l m) (fun z => f z.1 z.2) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [Dye.plus,ih]
    simp [crossList,total,Function.comp_def]

variable (F : Levels s E A b h)

def core (q t : P) (x : V) := middle F ((q,x),(t,x))
def good (x : V) (q a t : P) :=
  A q a ∧ A a t ∧ joint s q a x ∧ joint s q t x ∧ core F q t x ∧ core F a t x
def bad (x : V) (q t : P) := A q t ∧ joint s q t x ∧ ¬ core F q t x

theorem asHit (L : Law E A s k) (o : A q t) (e : joint s q t x) :
    ((q,x),(t,x)) ∈ meets s A :=
  sel.mpr ⟨sel.mpr ⟨inSquare.mpr e,rfl,fun z => distinct L o (Prod.mk.inj z).1⟩,o⟩

theorem failCost (L : Law E A s k) (D : Data E s ps vs) (q t : P) :
    total vs (fun x => flag (bad F x q t)) ≤ 2*b := by
  rw [flags]
  apply Nat.le_trans _ (Nat.le_of_eq (List.length_range (n := 2*b)))
  apply cardMap (f := ticket F q t) (sub.nodup D.vertices)
  · intro x m
    obtain ⟨o,j,_⟩ := (sel.mp m).2
    have := F.small _ _ _ o j
    apply List.mem_range.mpr
    unfold ticket; split <;> omega
  intro x m y n e
  obtain ⟨o,j,w⟩ := (sel.mp m).2
  obtain ⟨o',j',w'⟩ := (sel.mp n).2
  have eq := uniqueTicket F L (asHit L o j) (asHit L o' j') w w' rfl e
  exact (Prod.mk.inj (Prod.mk.inj eq).1).2

theorem different (L : Law E A s k) (hk : 4 ≤ k)
    (g : good F x q a t) (f : good F y q a r) (tr : A t r) :
    F.rank q t ≠ F.rank q r := by
  obtain ⟨qa,at',m,tx,_,u,v,B,_⟩ := g
  obtain ⟨_,_,n,ry,⟨i,j,C,e,d⟩,_⟩ := f
  exact F.separate q t r y i j (L.ord.trans _ _ _ qa at') tr ry C e d
    (fun _ w => across L hk qa at' tr m n tx ry ⟨u,v,B⟩ C w) ⟨x,tx⟩

theorem successCost (L : Law E A s k) (D : Data E s ps vs) (hk : 4 ≤ k) (q a : P) :
    total vs (fun x => total ps (fun t => flag (good F x q a t))) ≤ h := by
  rw [crossSum,flags]
  apply Nat.le_trans _ (Nat.le_of_eq (List.length_range (n := h)))
  apply cardMap (f := fun z => F.rank q z.2) (sub.nodup (crossND D.vertices D.labels))
  · rintro ⟨x,t⟩ m
    obtain ⟨qa,at',_,tx,_⟩ := (sel.mp m).2
    exact List.mem_range.mpr (F.low _ _ _ (L.ord.trans _ _ _ qa at') tx)
  rintro ⟨x,t⟩ m ⟨y,r⟩ n e
  have g : good F x q a t := (sel.mp m).2
  have f : good F y q a r := (sel.mp n).2
  by_cases eq : t=r
  · subst r
    obtain ⟨qa,at',m',tx,_⟩ := g
    have p : present s (q,a) x := ⟨distinct L qa,m'⟩
    have p' : present s (q,a) y := ⟨distinct L qa,f.2.2.1⟩
    have other : ¬has (q,a) t := fun z => z.elim (distinct L (L.ord.trans _ _ _ qa at'))
      (distinct L at')
    exact Prod.ext (L.third p p' other tx.2 f.2.2.2.1.2) rfl
  rcases L.ord.total _ _ eq with z|z
  · exact False.elim (different F L hk g f z e)
  exact False.elim (different F L hk f g z e.symm)
end Bridge.Clean.Time.Nest
