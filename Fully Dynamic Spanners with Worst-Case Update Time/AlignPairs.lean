import Restore
import DynamicSpanners.Records
namespace DynamicSpanners.Align
open Regroup.Link Restore Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def color (G : Graph V) (S : Finset V) (v : V) :=
  let X := nbr G v ∩ S
  if h : X.Nonempty then some (X.min' h) else none

theorem free (G : Graph V) (S : Finset V) (v : V) :
    color G S v = none ↔ nbr G v ∩ S = ∅ := by
  simp [color,nonempty_iff_ne_empty]

theorem least (G : Graph V) (S : Finset V) (v c : V) :
    color G S v = some c ↔ c ∈ nbr G v ∩ S ∧ ∀ x ∈ nbr G v ∩ S, c ≤ x := by
  dsimp only [color]
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun a => a ▸ And.intro (min'_mem _ h) (fun _ m => min'_le _ _ m),
      fun ⟨m,b⟩ => le_antisymm (min'_le _ _ m) (b _ (min'_mem _ h))⟩
  next h =>
    simp only [not_nonempty_iff_eq_empty.mp h,notMem_empty,false_and]
    simp

theorem agrees (G : Graph V) (S : Finset V) (v c : V) :
    color G S v = some c ↔ c ∈ centers G S v := by
  rw [least,centers]
  constructor
  · rintro ⟨a,b⟩
    by_contra h
    obtain ⟨y,m⟩ := card_pos.mp (show 0 < (first 1 (nbr G v ∩ S)).card by
      rw [first_size];exact lt_min (by decide) (card_pos.mpr ⟨c,a⟩))
    exact (earlier m a h).not_ge (b _ (first_sub _ _ m))
  · intro m
    refine ⟨first_sub _ _ m,fun x a => ?_⟩
    by_cases k : x ∈ first 1 (nbr G v ∩ S)
    · exact (card_le_one.mp (centers_size G S v) c m x k).le
    · exact (earlier m a k).le

abbrev Entry (V : Type*) := V × Option V × V
structure ClusterMap (V : Type*) where
  tag : V → Option V
  rows : Finset (Entry V)

def directory (c : V → Option V) (A : Graph V) :=
  A.image fun e => (e.2,c e.1,e.1)

omit [Fintype V] in
theorem listed {c : V → Option V} {A : Graph V} {v u : V} {j : Option V} :
    (v,j,u) ∈ directory c A ↔ (u,v) ∈ A ∧ c u = j := by
  simp only [directory,mem_image,Prod.mk.injEq]
  exact ⟨by rintro ⟨⟨x,y⟩,a,rfl,b,rfl⟩;exact ⟨a,b⟩,
    fun ⟨a,b⟩ => ⟨(u,v),a,rfl,b,rfl⟩⟩

def full (G : Graph V) (S : Finset V) : ClusterMap V :=
  ⟨color G S,directory (color G S) G⟩

def recode (H : Graph V) (S : Finset V) (e : V × V) (c : V → Option V) :=
  fun x => if x ∈ ({e.1,e.2} : Finset V) then color H S x else c x

def rewriteAt (G : Graph V) (S : Finset V) (e : V × V) (r : ClusterMap V) : ClusterMap V :=
  let H := flip G e
  let c := recode H S e r.tag
  ⟨c,(r.rows \ directory r.tag (scan G e.1 e.2)) ∪ directory c (scan H e.1 e.2)⟩

theorem scanned (G : Graph V) (e : V × V) (u v : V) :
    (u,v) ∈ scan G e.1 e.2 ↔ u ∈ ({e.1,e.2} : Finset V) ∧ (u,v) ∈ G := by
  simp [scan,out];grind

theorem tag_ok (G : Graph V) (S : Finset V) (e : V × V) :
    recode (flip G e) S e (color G S) = color (flip G e) S := by
  funext x
  unfold recode
  split
  · rfl
  next n =>
    have a : nbr G x = nbr (flip G e) x := by
      simp at n
      ext y
      simp only [mem_nbr,Adj,flip_mem]
      grind
    rw [color,color,a]

theorem rewrite_ok (G : Graph V) (S : Finset V) (e : V × V) :
    rewriteAt G S e (full G S) = full (flip G e) S := by
  simp only [rewriteAt,full,tag_ok,ClusterMap.mk.injEq,true_and]
  ext ⟨v,j,u⟩
  simp only [mem_union,mem_sdiff,listed,scanned]
  by_cases m : u ∈ ({e.1,e.2} : Finset V)
  · simp only [m,true_and];grind
  · have a := congrFun (tag_ok G S e) u
    simp only [recode,m,ite_false] at a
    have off : (u,v) ≠ e := by rintro rfl;simp at m
    simp [flip_mem,m,a,off]
end DynamicSpanners.Align
