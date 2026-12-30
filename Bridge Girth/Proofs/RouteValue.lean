import RouteLoad
set_option autoImplicit false
namespace Bridge.Clean.LP
open Std Lean.Grind
open OrderedRing
open scoped Classical
variable {R X : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {a b B : R} {xs : List X} {x : X}
attribute [local instance] Semiring.natCast Ring.intCast
variable {u : Env X R} {f g : Form X R} {fs : List (Form X R)}
open Network Node Dye
variable {P V W : Type} {G : Node P V W → Node P V W → Prop} {ds : List P}
    {key : X → P × List (Link P V W)} {l z : List X} {rs : List P} {K : Nat}

structure Witness (R : Type) [Field R] [LE R] (G : Node P V W → Node P V W → Prop)
    (ds : List P) (con : Bool) (cost : Nat) (price : Nat) where
  index : Type
  xs : List index
  l : List index
  z : List index
  key : index → P × List (Link P V W)
  u : index → R
  B : Nat
  nd : xs.Nodup
  cols : l ⊆ xs
  quota : z ⊆ xs
  routes : Routes G ds l key
  feasible : Program xs (B:R) (edgeSets l key) (channels l key (if con then ds else [])) z u
  ratio : (cost:R) ≤ (price:R)*amount u (if con then z else l)

theorem integerBound {c k b w : Nat} (a : (c:R)≤(k:R)*B)
    (v : B*(b:R)≤(w:R)) : c*b≤k*w := by
  have u := mul_le_mul_of_nonneg_right a (natCast_nonneg (a:=b))
  have e := mul_le_mul_of_nonneg_left v (natCast_nonneg (a:=k))
  apply natural (R:=R)
  grind

theorem integral {c k : Nat} {con : Bool} (h : Witness R G ds con c k) :
    ∃ F b j, Sends G ds F b ∧ (con=true → Level ds F j) ∧ c*b≤k*(if con then j else F.length) := by
  have a : ∀ i∈edgeSets h.l h.key, i ⊆ h.xs := by
    intro i m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact fun _ i => h.cols (sel.mp i).1
  have r : ∀ i∈channels h.l h.key (if con then ds else []), i ⊆ h.xs := by
    intro i m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact fun _ i => h.cols (sel.mp i).1
  let obj := if con then h.z else h.l
  have o : obj ⊆ h.xs := by unfold obj;split;exact h.quota;exact h.cols
  obtain ⟨v,b,w,_,best,p,e,u,l⟩ := rationalFlow h.nd nat a r h.quota o h.feasible
  refine ⟨_,b,total h.z w,sends h.routes p u,?_,?_⟩
  · intro eq t i
    rw [usage]
    exact l _ (List.mem_map.mpr ⟨t,by simpa [eq],rfl⟩)
  have up := mul_le_mul_of_nonneg_right (best _ h.feasible) (natCast_nonneg (a:=b))
  rw [e] at up
  have bound := integerBound h.ratio up
  rw [size]
  simpa only [obj,apply_ite (fun i => total i w)] using bound
end Bridge.Clean.LP
