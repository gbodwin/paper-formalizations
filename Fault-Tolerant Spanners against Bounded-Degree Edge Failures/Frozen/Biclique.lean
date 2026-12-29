prelude
import Cycles

namespace Girth
open JointCover Fabric
abbrev Edge (n : Nat) := Fin n × Fin n
variable {n f N : Nat} {G : List (Edge n)}

/-- n groups of f consecutive indices, followed by isolated padding. -/
structure Layout (n f N : Nat) : Prop where
  hn : 0 < n
  hf : 0 < f
  space : n*f ≤ N

namespace Layout
variable (w : Layout n f N)
include w

def code (w : Layout n f N) (v : Fin n) (i : Fin f) : Fin N :=
  ⟨i.val+v.val*f,by
    have h := Nat.le_trans (Nat.mul_le_mul_right f v.isLt) w.space
    rw [Nat.succ_mul] at h
    omega⟩

def orig (w : Layout n f N) (x : Fin N) : Fin n :=
  if h : x.val/f < n then ⟨x.val/f,h⟩ else ⟨0,w.hn⟩

theorem orig_code (v : Fin n) (i : Fin f) : w.orig (w.code v i) = v := by
  have h : (w.code v i).val/f = v.val := by
    simp [code,Nat.add_mul_div_right _ _ w.hf,Nat.div_eq_of_lt i.isLt]
  unfold orig
  split
  next => exact Fin.ext h
  next no => exact False.elim (no (h ▸ v.isLt))

theorem inj (v : Fin n) (i j : Fin f) (he : w.code v i = w.code v j) : i = j := by
  have := congrArg Fin.val he
  simp [code] at this
  exact Fin.ext this

def parent (w : Layout n f N) (a : Edge N) : Edge n := (w.orig a.1,w.orig a.2)

def edge (w : Layout n f N) (e : Edge n) (p : Edge f) : Edge N :=
  (w.code e.1 p.1,w.code e.2 p.2)

def square (f : Nat) : List (Edge f) :=
  (List.finRange f).flatMap fun i => (List.finRange f).map fun j => (i,j)

def block (w : Layout n f N) (e : Edge n) := (square f).map (w.edge e)
def blow (w : Layout n f N) (G : List (Edge n)) := G.flatMap w.block

theorem parent_eq (e : Edge n) (a : Edge N) (ha : a ∈ w.block e) : w.parent a = e := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
  simp [parent,edge,w.orig_code]

theorem block_nd (e : Edge n) : (w.block e).Nodup := by
  have hs : (square f).Nodup := by
    apply Grid.uniqJoin (Balls.distinct_indices f) Prod.fst
    · intro i; exact Grid.uniqMap (Balls.distinct_indices f) (by simp)
    · intro i a ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      rfl
  apply Grid.uniqMap hs
  intro i j h
  exact Prod.ext (w.inj _ _ _ (Prod.mk.inj h).1) (w.inj _ _ _ (Prod.mk.inj h).2)

theorem member {a : Edge N} (ha : a ∈ w.blow G) :
    w.parent a ∈ G ∧ a ∈ w.block (w.parent a) := by
  obtain ⟨e,he,h⟩ := List.mem_flatMap.mp ha
  rw [w.parent_eq e a h]
  exact ⟨he,h⟩

theorem simple (h : Simple G) : Simple (w.blow G) := by
  refine ⟨Grid.uniqJoin h.distinct w.parent w.block_nd w.parent_eq,?_,?_⟩
  · intro a ha e
    exact h.noLoops _ (w.member ha).1 (congrArg w.orig e)
  · intro a ha hb
    exact h.noReverse _ (w.member ha).1 (w.member hb).1

theorem count (G : List (Edge n)) : (w.blow G).length = G.length*(f*f) := by
  have h : (square f).length = f*f := by
    rw [square,List.length_flatMap]
    change mass (List.finRange f) (fun i => ((List.finRange f).map (Prod.mk i)).length) = _
    simp [mconst]
  rw [blow,List.length_flatMap]
  change mass G (fun e => (w.block e).length) = _
  simp [block,h,mconst]

theorem once (v : Fin n) (x : Fin N) :
    mass (List.finRange f) (fun i => hit x (w.code v i)) ≤ 1 := by
  have h := oneHit (Grid.uniqMap (Balls.distinct_indices f) (w.inj v)) x
  rwa [mapMass] at h

theorem degree {e : Edge n} (hd : e.1 ≠ e.2) (x : Fin N) :
    load id (w.block e) x ≤ f := by
  rw [load,block,mapMass,square,mjoin]
  by_cases h : w.orig x = e.1
  · have hr (i : Fin f) : w.code e.2 i ≠ x := by
      intro he
      exact hd (h.symm.trans (by rw [← he,w.orig_code]))
    have heq (i : Fin f) :
        mass ((List.finRange f).map (Prod.mk i)) (fun p => incident id x (w.edge e p)) =
          hit x (w.code e.1 i)*f := by
      rw [mapMass]
      simp [incident,edge,hr,mconst,hit,Nat.mul_comm]
    simp only [heq,mscale]
    simpa using Nat.mul_le_mul_right f (w.once e.1 x)
  · have hr (i : Fin f) : w.code e.1 i ≠ x := by
      intro he
      exact h (by rw [← he,w.orig_code])
    apply Nat.le_trans _ (show mass (List.finRange f) (fun _ => 1) ≤ f by simp [mconst])
    apply mono
    intro i _
    rw [mapMass]
    simpa [incident,edge,hr,hit] using w.once e.2 x
end Layout
end Girth
