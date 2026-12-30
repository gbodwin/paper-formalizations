import CutRatio
set_option autoImplicit false
namespace Bridge.Clean.Offline
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {P V Q W : Type} {E : Edge P V} {F : Edge Q W} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T k : Nat}

namespace Forest
open Three Dye

inductive Vertex
| src (c : Nat)
| li (x : Nat)
| lo (x : Nat)
| ri (y : Nat)
| ro (y : Nat)
| dst (c : Nat)

open Vertex

/-- In the split graph a branch has precisely five arcs. The second
and fourth have unit cost and the others cost zero. -/
inductive Uses (r : Row) : Vertex → Vertex → Prop
| enter : Uses r (src r.c) (li r.a)
| left : Uses r (li r.a) (lo r.a)
| middle : Uses r (lo r.a) (ri r.b)
| right : Uses r (ri r.b) (ro r.b)
| exit : Uses r (ro r.b) (dst r.c)

def EdgeOf (s : List Row) (x y : Vertex) := ∃ r∈s, Uses r x y
def paid (u v : List Nat) (x y : Vertex) :=
  (∀ i, x=li i → y=lo i → i∈u) ∧ (∀ j, x=ri j → y=ro j → j∈v)
def Sub (s : List Row) (u v : List Nat) (x y : Vertex) :=
  EdgeOf s x y ∧ paid u v x y

variable {s : List Row} {i j c k : Nat} {u v cs : List Nat} {x y : Vertex} {r q : Row}

theorem branch (m : r∈s) : Travel (EdgeOf s) (src r.c) (dst r.c) 5 :=
  .step ⟨r,m,.enter⟩ (.step ⟨r,m,.left⟩ (.step ⟨r,m,.middle⟩
    (.step ⟨r,m,.right⟩ (.step ⟨r,m,.exit⟩ (.nil _)))))

theorem disjoint (a : Induced (·∈s)) (i : r∈s) (j : q∈s)
    (eq : r.c=q.c) (p : Uses r x y) (b : Uses q x y) : r=q := by
  suffices ∀ {z t}, Uses q z t → x=z → y=t → r=q from this b rfl rfl
  intro z t h u v
  cases p <;> cases h <;> try contradiction
  · exact a.left i j eq (li.inj v)
  · exact a.left i j eq (li.inj u)
  · exact a.left i j eq (lo.inj u)
  · exact a.right i j eq (ri.inj u)
  exact a.right i j eq (ro.inj u)

/-- Multiply capacities and flows by b. Each branch supplies one
unit, so b branches supply b units. The correct edge-specific sum
is bounded by one, even on the zero-cost arcs. -/
theorem fractional (a : Induced (·∈s)) (nd : s.Nodup) {b : Nat}
    (size : ∀ c∈cs, mass s Row.c c=b) :
    (∀ r∈s, Travel (EdgeOf s) (src r.c) (dst r.c) 5) ∧
    ∀ c∈cs, mass s Row.c c=b ∧
      ∀ x y, count s (fun r => r.c=c ∧ Uses r x y) ≤ 1 := by
  refine ⟨fun _ t => branch t,fun c m => ⟨size c m,?_⟩⟩
  intro x y
  change _ ≤ [()].length
  apply cardMap (f:=fun _ => ()) (sub.nodup nd) _ (by simp)
  intro r i q j _
  obtain ⟨i,b,u⟩ := sel.mp i
  obtain ⟨j,e,w⟩ := sel.mp j
  exact disjoint a i j (b.trans e.symm) u w

/-- Literal v4 constraint, after clearing denominators. -/
theorem printed {b : Nat} (weights : List Nat) (flows : List Nat) (caps : Nat → Nat)
    (unitFlow : b ≤ flows.sum) (literal : ∀ e∈weights, flows.sum ≤ caps e) :
    ∀ e∈weights, b ≤ caps e :=
  fun e i => Nat.le_trans unitFlow (literal e i)

theorem enter (m : Sub s u v (src c) x) : ∃ r∈s, r.c=c ∧ x=li r.a := by
  obtain ⟨⟨r,i,h⟩,_⟩ := m
  generalize eq : src c=z at h
  cases h <;> try contradiction
  exact ⟨r,i,(src.inj eq).symm,rfl⟩

theorem first (m : Sub s u v (li i) x) : x=lo i ∧ i∈u := by
  obtain ⟨⟨r,_,h⟩,b,_⟩ := m
  generalize eq : li i=z at h
  cases h <;> try contradiction
  have e := li.inj eq
  subst i
  exact ⟨rfl,b _ rfl rfl⟩

theorem across (m : Sub s u v (lo i) x) : ∃ r∈s, r.a=i ∧ x=ri r.b := by
  obtain ⟨⟨r,i,h⟩,_⟩ := m
  generalize eq : lo _=z at h
  cases h <;> try contradiction
  exact ⟨r,i,(lo.inj eq).symm,rfl⟩

theorem second (m : Sub s u v (ri i) x) : x=ro i ∧ i∈v := by
  obtain ⟨⟨r,_,h⟩,_,b⟩ := m
  generalize eq : ri i=z at h
  cases h <;> try contradiction
  have e := ri.inj eq
  subst i
  exact ⟨rfl,b _ rfl rfl⟩

theorem leave (m : Sub s u v (ro i) x) : ∃ r∈s, r.b=i ∧ x=dst r.c := by
  obtain ⟨⟨r,j,h⟩,_⟩ := m
  generalize eq : ro i=z at h
  cases h <;> try contradiction
  exact ⟨r,j,(ro.inj eq).symm,rfl⟩

theorem finish (p : Travel (Sub s u v) (dst i) (dst j) k) : i=j := by
  cases p with
  | nil => rfl
  | step m _ =>
    obtain ⟨⟨_,_,h⟩,_⟩ := m
    cases h

theorem forced (a : Induced (·∈s)) (p : Travel (Sub s u v) (src c) (dst c) k) :
    ∃ r∈s, r.c=c ∧ r.a∈u ∧ r.b∈v := by
  cases p with
  | step m p =>
    obtain ⟨r,i,eq,rfl⟩ := enter m
    cases p with
    | step m p =>
      obtain ⟨rfl,l⟩ := first m
      cases p with
      | step m p =>
        obtain ⟨q,j,h,rfl⟩ := across m
        cases p with
        | step m p =>
          obtain ⟨rfl,t⟩ := second m
          cases p with
          | step m p =>
            obtain ⟨w,k',b,rfl⟩ := leave m
            have z := a.cross k' i j ((finish p).trans eq.symm) h.symm b
            subst w
            exact ⟨r,i,eq,l,b.symm ▸ t⟩

theorem integral (a : Induced (·∈s)) (nd : cs.Nodup)
    (serve : ∀ c∈cs, ∃ k, Travel (Sub s u v) (src c) (dst c) k) :
    cs.length ≤ (u.length+v.length)^2 := by
  rw [Nat.pow_two,← List.length_append,← squareSize]
  apply Time.Nest.Scale.Iter.byChoice (fun c e => ∃ r∈s, r.c=c ∧ (r.a,r.b)=e) nd
  · intro c m
    obtain ⟨_,t⟩ := serve _ m
    obtain ⟨r,i,b,l,h⟩ := forced a t
    exact ⟨_,squareMem.mpr ⟨List.mem_append.mpr (.inl l),
      List.mem_append.mpr (.inr h)⟩,r,i,b,rfl⟩
  rintro c d e ⟨r,i,p,f⟩ ⟨q,j,b,g⟩
  obtain ⟨l,h⟩ := Prod.mk.inj (f.trans g.symm)
  exact p.symm.trans ((congrArg Row.c (a.unique i j l h)).trans b)
end Forest
end Bridge.Clean.Offline
