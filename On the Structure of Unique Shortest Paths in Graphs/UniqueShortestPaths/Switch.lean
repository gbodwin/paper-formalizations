import UniqueShortestPaths.Shadow
import UniqueShortestPaths.Unordered
import Mathlib.Data.List.Infix

/-! The first conclusion of Lemma 4.2 does not extend to unordered
matching. This certificate uses triangles, with fixed marks (the pairs
of endpoints occur once each). The directed lemma remains unchanged. -/
namespace UniqueShortestPaths.SwitchExample
abbrev V := Fin 6
abbrev S := V × Bool
variable {U : Type*}

structure Triangles (U : Type*) where
  a : V → U
  b : V → U
  x : V → U
  y : V → U

namespace Triangles
variable (t : Triangles U)
def colorful (i : V) : Path U := .step (t.a i) (.step (t.x i) (.last (t.b i)))
def gray (i : V) : Path U := .step (t.a i) (.step (t.y i) (.last (t.b i)))
def endpoint (s : S) : U := if s.2 then t.b s.1 else t.a s.1
def left (s : S) := (t.x s.1,t.endpoint s)
def right (s : S) := (t.y s.1,t.endpoint s)
def projects (f : U → V) (d : Triangles V) :=
  (∀ i, f (t.a i) = d.a i) ∧ (∀ i, f (t.b i) = d.b i) ∧
  (∀ i, f (t.x i) = d.x i) ∧ (∀ i, f (t.y i) = d.y i)
def good (m : S → S) := ∀ s, Unordered (t.left s) (t.right (m s))
theorem map {f : U → V} {d : Triangles V} {m : S → S} (h : t.projects f d)
    (hm : t.good m) : d.good m := by
  obtain ⟨ha,hb,hx,hy⟩ := h
  intro s
  have he (u : S) : f (t.endpoint u) = d.endpoint u := by
    simp [endpoint,apply_ite f,ha,hb]
  rcases hm s with e|e
  · left
    simpa [left,right,hx,hy,he] using congrArg (Prod.map f f) e
  right
  simpa [left,right,hx,hy,he] using congrArg (Prod.map f f) e
end Triangles

open Triangles
def d : Triangles V := ⟨![0,0,1,3,3,4], ![1,2,2,4,5,5],
  ![4,3,5,1,0,2], ![3,5,4,0,2,1]⟩

def exampleMatch : S → S := fun s =>
  (if s.2 then (![ (2,false), (4,false), (1,true), (5,false), (1,false), (4,true) ] : V → S)
  else ![(3,true),(0,false),(5,true),(0,true),(3,false),(2,true)]) s.1

theorem possible : ∃ m : S ≃ S, d.good m := by
  have hi : ∀ i j, exampleMatch i = exampleMatch j → i = j := by decide +kernel
  refine ⟨Equiv.ofBijective exampleMatch (Finite.injective_iff_bijective.mp (fun _ _ => hi _ _)),?_⟩
  change ∀ s, d.left s = d.right (exampleMatch s) ∨ d.left s = (d.right (exampleMatch s)).swap
  decide +kernel

theorem forced {m : S → S} (hm : d.good m) :
    m (0,false) = (3,true) ∧ m (3,false) = (0,true) := by
  have test : ∀ s : S, ((d.left (0,false) = d.right s ∨
      d.left (0,false) = (d.right s).swap) → s = (3,true)) ∧
      ((d.left (3,false) = d.right s ∨
      d.left (3,false) = (d.right s).swap) → s = (0,true)) := by decide +kernel
  exact ⟨(test _).1 (hm _),(test _).2 (hm _)⟩

/-- Allow arbitrary splitting of the six labels, keeping only endpoint
identifications and the ordinary matches. Even this forces a shared pair. -/
theorem parallel (t : Triangles U) (f : U → V) (hp : t.projects f d)
    (m : S → S) (hm : t.good m) :
    t.x 0 = t.b 3 ∧ t.x 3 = t.b 0 ∧ t.x 0 ≠ t.x 3 ∧
    (t.x 0,t.b 0) ∈ (t.colorful 0).sides ∧
    (t.b 0,t.x 0) ∈ (t.colorful 3).sides := by
  obtain ⟨h0,h3⟩ := forced (t.map hp hm)
  have e0 := hm (0,false)
  have e3 := hm (3,false)
  rw [h0] at e0
  rw [h3] at e3
  have nn (i j : V) (h : d.x i ≠ d.y j) : t.x i ≠ t.y j := by
    intro e
    exact h (by rw [← hp.2.2.1,← hp.2.2.2,e])
  have a : t.x 0 = t.b 3 := by
    rcases e0 with e|e
    · exact False.elim (nn 0 3 (by decide) (congrArg Prod.fst e))
    exact congrArg Prod.fst e
  have b : t.x 3 = t.b 0 := by
    rcases e3 with e|e
    · exact False.elim (nn 3 0 (by decide) (congrArg Prod.fst e))
    exact congrArg Prod.fst e
  refine ⟨a,b,fun h => ?_,by simp [colorful,Path.sides,Path.source],?_⟩
  · exact (by decide : d.x 0 ≠ d.x 3) (by rw [← hp.2.2.1,← hp.2.2.1,h])
  simp [colorful,Path.sides,Path.source,a,b]

def parts (p : Path V) :=
  (p.nodes.tails.flatMap List.inits).filter (fun l => l.head? != l.getLast?)

def words := [false,true].flatMap (fun b => List.ofFn (fun i => both d.colorful (b,i)))
def pieces := words.flatMap parts

theorem included {i} {p : Path V} (h : p.nodes <:+: (both d.colorful i).nodes)
    (hn : p.source ≠ p.target) : p.nodes ∈ pieces := by
  obtain ⟨t,h1,h2⟩ := List.infix_iff_prefix_suffix.mp h
  apply List.mem_flatMap.mpr
  refine ⟨both d.colorful i,?_,?_⟩
  · apply List.mem_flatMap.mpr
    exact ⟨i.1,by cases i.1 <;> simp,List.mem_ofFn.mpr ⟨i.2,rfl⟩⟩
  unfold parts
  refine List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨t,(List.mem_tails _ _).mpr h2,(List.mem_inits _ _).mpr h1⟩,?_⟩
  simp [(Shadow.ends p).1,(Shadow.ends p).2,hn]

set_option maxHeartbeats 2000000 in
theorem regular : (∀ i, (d.colorful i).Simple) ∧ Consistent (both d.colorful) := by
  have h : ∀ i, (d.colorful i).nodes.Nodup := by decide +kernel
  have check : ∀ a ∈ pieces, ∀ b ∈ pieces, a.head? = b.head? →
      a.getLast? = b.getLast? → a = b := by decide +kernel
  refine ⟨h,fun i j p q hp hq hs ht hn => Path.nodes_inj ?_⟩
  refine check _ (included hp hn) _ (included hq (by rwa [← hs,← ht])) ?_ ?_
  · rw [(Shadow.ends p).1,(Shadow.ends q).1,hs]
  rw [(Shadow.ends p).2,(Shadow.ends q).2,ht]

end UniqueShortestPaths.SwitchExample
