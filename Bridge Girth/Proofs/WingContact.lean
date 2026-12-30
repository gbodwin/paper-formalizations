import WingOptionalClean
set_option autoImplicit false
namespace Bridge.Clean.Wing
open Time Time.Nest
variable {P V Y : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {k : Nat} {q a t : P} {x y z : V} {b : P × V → Y}

/-- The distinguished pivot starts its first arc at x. The river t
must leave the pivot block strictly to its left. -/
def Leaves (E : Edge P V) (A : P → P → Prop) (s : Rows P V) (b : P × V → Y)
    (q t : P) (x : V) :=
  A q t ∧ joint s q t x ∧ ∃ y, joint s q t y ∧ E q y x ∧ b (q,y)≠b (q,x)

def PriorContact (E : Edge P V) (A : P → P → Prop) (s : Rows P V) (b : P × V → Y)
    (q t : P) (x : V) :=
  ∃ a, A a t ∧ Leaves E A s b q a x

def Blocks (E : Edge P V) (b : P × V → Y) :=
  ∀ q x y z, E q x y → E q y z → b (q,x)=b (q,z) → b (q,x)=b (q,y)

theorem firstContact (law : Law E A s k) (hk : 3≤k) (blocks : Blocks E b)
    (m : Leaves E A s b q t x) (prior : PriorContact E A s b q t x)
    (i : joint s q t z) (u : E q z x) (eq : b (q,z)=b (q,x)) : False := by
  obtain ⟨a,at',qa,j,y,h,e,ne⟩ := prior
  have zy := Time.Nest.left law hk qa at' j h m.2.1 i e u
  exact ne ((blocks q z y x zy e eq).symm.trans eq)

theorem injectContact (law : Law E A s k) (hk : 3≤k) (blocks : Blocks E b)
    (i : Leaves E A s b q t x) (j : Leaves E A s b q t y)
    (m : PriorContact E A s b q t x) (n : PriorContact E A s b q t y)
    (eq : b (q,x)=b (q,y)) : x=y := by
  apply Classical.byContradiction
  intro ne
  rcases law.sys.total i.2.1.1 j.2.1.1 ne with e|e
  · exact firstContact law hk blocks j n i.2.1 e eq
  exact firstContact law hk blocks i m j.2.1 e eq.symm

/-- Charge only the fragment-parent pairs actually used by the chosen events. -/
theorem totalContacts (law : Law E A s k) (hk : 3≤k) (blocks : Blocks E b)
    (parent : Y → P) (owns : ∀ z∈s, parent (b z)=z.1)
    (events : List ((P × V) × P)) (live : Rows P V) (ports : List (Y × P))
    (nd : events.Nodup)
    (valid : ∀ e∈events, Leaves E A s b e.1.1 e.2 e.1.2 ∧ e.1∈live ∧ (b e.1,e.2)∈ports) :
    events.length ≤ live.length + ports.length := by
  let prev := fun e : (P × V) × P => PriorContact E A s b e.1.1 e.2 e.1.2
  rw [←part events prev,Nat.add_comm]
  apply Nat.add_le_add
  · apply cardMap (f:=Prod.fst) (sub.nodup nd) live
      (fun e m => (valid _ (sel.mp m).1).2.1)
    rintro ⟨i,t⟩ m ⟨j,u⟩ n eq
    change i=j at eq;subst j
    by_cases same : t=u
    · rw [same]
    rcases law.ord.total t u same with a|a
    · exact False.elim ((sel.mp n).2 ⟨_,a,(valid _ (sel.mp m).1).1⟩)
    exact False.elim ((sel.mp m).2 ⟨_,a,(valid _ (sel.mp n).1).1⟩)
  apply cardMap (f:=fun e => (b e.1,e.2)) (sub.nodup nd) ports
    (fun e m => (valid _ (sel.mp m).1).2.2)
  rintro ⟨⟨q,x⟩,t⟩ m ⟨⟨a,y⟩,u⟩ n eq
  obtain ⟨z,h⟩ := Prod.mk.inj eq
  change t=u at h;subst u
  have i : Leaves E A s b q t x := (valid _ (sel.mp m).1).1
  have j : Leaves E A s b a t y := (valid _ (sel.mp n).1).1
  have same : q=a := (owns (q,x) i.2.1.1).symm.trans
    ((congrArg parent z).trans (owns (a,y) j.2.1.1))
  subst a
  have := injectContact law hk blocks i j (sel.mp m).2 (sel.mp n).2 z
  rw [this]
end Bridge.Clean.Wing
