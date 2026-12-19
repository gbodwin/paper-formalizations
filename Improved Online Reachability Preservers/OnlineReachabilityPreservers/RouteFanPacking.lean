import OnlineReachabilityPreservers.RouteFan

/-! The two kinds of charge force disjoint deletions on a fan. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore.Fan
open Finset HalfCrossing Comparison
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {q : ℕ}
local notation "V" => Fin (q+2)
local notation "I" => Fin (2*q+1)

def leaf (a : Fin q) : V := ⟨a.val+2,by omega⟩
def first (a : Fin q) : I := ⟨a.val,by omega⟩
def second (a : Fin q) : I := ⟨q+a.val,by omega⟩
def last (q : ℕ) : Fin (2*q+1) := ⟨2*q,by omega⟩

theorem moves {i : I} {x z : V} (eq : edge q i = (x,z)) :
    Before (rows q) i x z ∧ opening (rows q) 2 x (i,z) := by
  have less := increasing i
  rw [eq] at less
  have ne : x ≠ z := ne_of_lt less
  have a : (rows q i).idxOf x = 0 := by simp [rows,eq]
  have b : (rows q i).idxOf z = 1 := by simp [rows,eq,ne]
  have step : Before (rows q) i x z :=
    ⟨by simp [rows,eq],by simp [rows,eq],by rw [a,b];decide⟩
  exact ⟨step,step,by simp [block,a,b]⟩

theorem top (q : ℕ) : Before (rows q) (last q) 0 1 ∧ opening (rows q) 2 0 (last q,1) := by
  apply moves
  simp [edge,last,show ¬2*q < q by omega]

theorem branch (a : Fin q) :
    leaf a ∈ direct (rows q) 0 ∧ leaf a ∈ tails (rows q) (last q,1) ∧
    descending (rows q) 2 0 (leaf a) (second a,leaf a) := by
  have u : edge q (first a) = (0,leaf a) := by simp [edge,first,leaf,a.isLt]
  have v : edge q (second a) = (1,leaf a) := by
    simp [edge,second,leaf,show q+a.val < 2*q by omega]
  have early : second a < last q := by change q + a.val < 2*q; omega
  refine ⟨mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,first a,(moves u).1⟩),
    mem_filter.mpr ⟨mem_univ _,second a,early.ne',(moves v).1⟩,rfl,last q,1,early,
    (top q).1,(moves v).2⟩

theorem cost (hq : 0 < q) {A : Finset (I × V)} (pack : Packed (rows q) 2 A) :
    q+1 ≤ (pieceIncidences (rows q) univ \ A).card := by
  let t : I × V := (last q,1)
  let f : Fin q → I × V := fun a => (second a,leaf a)
  have inj : Function.Injective f := by
    intro a b eq
    have h : (leaf a).val = (leaf b).val := congrArg (fun e : I × V => e.2.val) eq
    simp [leaf] at h
    omega
  have miss : t ∉ univ.image f := by
    intro h
    obtain ⟨a,_,e⟩ := mem_image.mp h
    have lt : second a < last q := by change q + a.val < 2*q; omega
    exact lt.ne (congrArg Prod.fst e)
  have sub : insert t (univ.image f) ⊆ pieceIncidences (rows q) univ \ A := by
    intro s on
    rcases mem_insert.mp on with rfl|h
    · have u := branch (⟨0,hq⟩ : Fin q)
      refine mem_sdiff.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,(top q).1.2.1⟩,fun active => ?_⟩
      exact disjoint_left.mp (pack.forward_clear 0 t active (top q).2) u.1 u.2.1
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    obtain ⟨d,_,e⟩ := branch a
    have on := e
    obtain ⟨_,i,y,_,_,op⟩ := on
    exact mem_sdiff.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,op.1.2.1⟩,
      fun active => pack.descending_clear 0 (leaf a) (f a) active e d⟩
  have pay := card_le_card sub
  rw [card_insert_of_notMem miss,card_image_of_injective _ inj,card_univ,Fintype.card_fin] at pay
  exact pay

theorem packing (hq : 0 < q) : PackingTest (rows q) 4 := by
  refine ⟨rows q,fun _ => List.Sublist.refl _,linear,?_⟩
  intro A _ h
  rw [width] at h
  have := cost hq h
  rw [total]
  omega

end OnlineReachabilityPreservers.Shore.Fan
