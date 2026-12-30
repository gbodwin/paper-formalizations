import LPSums
set_option autoImplicit false
namespace Bridge.Clean.LP
open Std Lean.Grind
open OrderedRing
open scoped Classical
variable {R X : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {a b B : R} {xs : List X} {x : X}
attribute [local instance] Semiring.natCast Ring.intCast
variable {u : Env X R} {f g : Form X R} {fs : List (Form X R)}

open Dye
variable {I J : List (List X)} {quota obj : List X}

def conditions (R X : Type) [Field R] (I J : List (List X)) (quota : List X) :
    List (Form X R) :=
  I.map (fun l u => 1 + amount u l * (-1)) ++
  J.map (fun l u => amount u l + amount u quota * (-1))

structure Program (xs : List X) (B : R) (I J : List (List X)) (quota : List X)
    (u : Env X R) : Prop where
  box : ∀ i∈xs, 0≤u i ∧ u i≤B
  loads : ∀ l∈I, amount u l ≤ 1
  levels : ∀ l∈J, amount u quota ≤ amount u l

theorem corresponds : Program xs B I J quota u ↔ Valid xs B (conditions R X I J quota) u := by
  simp only [Valid,conditions,List.forall_mem_append,List.forall_mem_map]
  constructor
  · rintro ⟨p,q,r⟩
    exact ⟨p,fun i h => by have := q i h;grind,fun i h => by have := r i h;grind⟩
  rintro ⟨p,q,r⟩
  exact ⟨p,fun i h => by have := q i h;grind,fun i h => by have := r i h;grind⟩

theorem rationalFlow (nd : xs.Nodup) (q : Q B) (li : ∀ l∈I, l⊆xs)
    (lj : ∀ l∈J, l⊆xs) (z : quota⊆xs) (e : obj⊆xs)
    (a : Program xs B I J quota u) :
    ∃ (v : Env X R) (d : Nat) (w : X → Nat),
      Program xs B I J quota v ∧ (∀ u', Program xs B I J quota u' → amount u' obj ≤ amount v obj) ∧
      0<d ∧ amount v obj * (d:R)=(total obj w:R) ∧
      (∀ l∈I, total l w≤d) ∧ (∀ l∈J, total quota w≤total l w) := by
  have lin : ∀ f∈conditions R X I J quota, Linear xs f := by
    simp only [conditions,List.forall_mem_append,List.forall_mem_map]
    exact ⟨fun l h => .add (.fixed Q.one) (.mul Q.one.neg (sums (li l h))),
      fun l h => .add (sums (lj l h)) (.mul Q.one.neg (sums z))⟩
  obtain ⟨v,p,b,d,w,r,s⟩ := maximum nd q lin (sums e) (corresponds.mp a)
  have t := corresponds.mpr p
  have eq : ∀ l : List X, l⊆xs → amount v l*(d:R)=(total l w:R) :=
    fun l h => clearSum (fun i m => s i (h m))
  refine ⟨v,d,w,t,fun _ h => b _ (corresponds.mp h),r,eq _ e,?_,?_⟩
  · intro l i
    apply natural (R:=R)
    have h := mul_le_mul_of_nonneg_right (t.loads l i) (natCast_nonneg (R:=R) (a:=d))
    rw [eq _ (li l i)] at h
    grind
  intro l i
  apply natural (R:=R)
  have h := mul_le_mul_of_nonneg_right (t.levels l i) (natCast_nonneg (R:=R) (a:=d))
  rw [eq _ (lj l i),eq _ z] at h
  exact h
end Bridge.Clean.LP
