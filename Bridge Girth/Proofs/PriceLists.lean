import CoreWindow
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}
open Cone
variable {X R : Type} {U : Units R}


def value (U : Units R) (w : X → R) (l : List X) :=
  l.foldr (fun x s => U.add (w x) s) U.zero

theorem sumAppend (w : X → R) (l t : List X) :
    value U w (l++t) = U.add (value U w l) (value U w t) := by
  induction l with
  | nil => simp [value,U.left]
  | cons a l ih =>
    change U.add (w a) (value U w (l++t)) = U.add (U.add (w a) (value U w l)) _
    rw [ih,U.assoc]

theorem equalSum (w : X → R) {l t : List X} (h : l.Perm t) :
    value U w l = value U w t := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (U.add (w a)) ih
  | swap a b l =>
    change U.add (w b) (U.add (w a) (value U w l)) =
      U.add (w a) (U.add (w b) (value U w l))
    rw [← U.assoc,← U.assoc,U.commute (w a) (w b)]
  | trans _ _ ih jh => exact ih.trans jh

abbrev PairTest (X : Type) := List X × List X

def compares (z : PairTest X) (w : X → Int) :=
  (z.2.map w).sum - (z.1.map w).sum

theorem sums (l : List X) (r s : Int) (u v : X → Int) :
    (l.map (fun x => r*u x+s*v x)).sum = r*(l.map u).sum+s*(l.map v).sum := by
  induction l with
  | nil => simp
  | cons a l h =>
    simp only [List.map_cons,List.sum_cons,h,Int.mul_add]; omega

theorem homog (z : PairTest X) : Hom (compares z) := by
  intro r s u v
  unfold compares
  rw [sums,sums,Int.mul_sub,Int.mul_sub]; omega

theorem collect (l : List (PairTest X)) (w : X → Int) :
    eval compares l w = ((l.flatMap Prod.snd).map w).sum - ((l.flatMap Prod.fst).map w).sum := by
  induction l with
  | nil => simp [eval]
  | cons a l ih =>
    rw [eval_cons,ih]
    simp only [compares,List.flatMap_cons,List.map_append,List.sum_append]
    omega

open scoped Classical
theorem repeatUnits (l : List X) (a : X) :
    (l.map (fun x => if x=a then (1:Int) else 0)).sum = (l.count a:Int) := by
  induction l with
  | nil => simp
  | cons x l h =>
    simp only [List.map_cons,List.sum_cons,h,List.count_cons]
    by_cases e : x=a <;> simp [e] <;> omega

theorem transferTest {l : List (PairTest X)} (w : X → R)
    (good : ∀ z ∈ l, U.lt (value U w z.1) (value U w z.2)) :
    ∃ v, solves compares l v := by
  apply (gordan (fun _ _ => homog _)).mpr
  rintro ⟨t,ne,sub,zero⟩
  have perm : (t.flatMap Prod.fst).Perm (t.flatMap Prod.snd) := by
    apply List.perm_iff_count.mpr
    intro a
    have h := zero (fun x => if x=a then (1:Int) else 0)
    rw [collect,repeatUnits,repeatUnits] at h; omega
  have strict : ∀ i : List (PairTest X), i ≠ [] → i ⊆ l →
      U.lt (value U w (i.flatMap Prod.fst)) (value U w (i.flatMap Prod.snd)) := by
    intro i
    induction i with
    | nil => simp
    | cons a i ih =>
      intro _ s
      have p := good _ (s List.mem_cons_self)
      by_cases e : i=[]
      · simpa [e] using p
      rw [List.flatMap_cons,List.flatMap_cons,sumAppend,sumAppend]
      exact U.both _ _ _ _ p (ih e (fun _ m => s (List.mem_cons_of_mem _ m)))
  have h := strict t ne sub
  rw [equalSum w perm] at h
  exact U.irrefl _ h

end Bridge.Clean.Hop.Core
