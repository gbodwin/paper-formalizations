import CoverSwap
set_option autoImplicit false
namespace Bridge.Clean.Stretch
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {n p a b j k m T K U B : Nat} {G H D l w : Arcs} {f g : Nat × Nat → Nat}
  {P : Type} {E : Edge P Nat} {A : P → P → Prop} {s : Rows P Nat} {ps rs : List P}

/-- Positive integer instances suffice for a lower bound against D21.
The numerator a and positive denominator b are common to every demand. -/
def fare (f : Nat × Nat → Nat) (l : Arcs) := (l.map f).sum

def Serves (G H D : Arcs) (f : Nat × Nat → Nat) (a b K : Nat) :=
  ∀ d∈D, ∀ l, Path G d.1 d.2 l → fare f l ≤ K →
    ∃ w, Path H d.1 d.2 w ∧ b * fare f w ≤ a * fare f l

def Cap (n p a b m : Nat) :=
  ∀ (G D : Arcs) (f : Nat × Nat → Nat),
    G.Nodup → D.Nodup → Within G (List.range n) → Within D (List.range n) →
    D.length=p → (∀ e∈G, 0<f e) →
    ∃ H, H.Sublist G ∧ H.length≤m ∧ ∀ K, Serves G H D f a b K

/-- The subgraph H need not itself be a prefix. -/
def Rigid (G D : Arcs) (f : Nat × Nat → Nat) (a b K : Nat) :=
  ∀ H : Arcs, (∀ d∈D, ∀ l, Path G d.1 d.2 l → fare f l ≤ K →
    ∃ w, Path H d.1 d.2 w ∧ w ⊆ G ∧ b * fare f w ≤ a * fare f l) → G ⊆ H

theorem member {e : Nat × Nat} (h : e ∈ w) : f e ≤ fare f w := by
  induction w with
  | nil => contradiction
  | cons r w ih =>
    simp only [fare,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|u
    · omega
    exact Nat.le_trans (ih u) (Nat.le_add_left _ _)

def extendPrice (G : Arcs) (f : Nat × Nat → Nat) (a K : Nat) (e : Nat × Nat) :=
  if e ∈ G then f e else a*K+1

theorem unchanged (h : w⊆G) :
    fare (extendPrice G f a K) w = fare f w := by
  unfold fare
  congr 1
  exact List.map_congr_left (fun _ i => by simp [extendPrice,h i])

theorem cheap (hb : 0<b) (h : b * fare (extendPrice G f a K) w ≤ a*K) :
    w ⊆ G := by
  intro e i
  have z := Nat.le_trans (member (f:=extendPrice G f a K) i)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ hb) h)
  by_cases s : e∈G
  · exact s
  simp [extendPrice,s] at z; omega

/-- A single additional demand certifies the new arcs, while the new
weights protect all earlier certificates against any finite stretch. -/
theorem insertRow (hb : 0<b) (old : Rigid G D f a b K)
    {x : Nat} {t : List Nat} (cl : Clear G (x::t)) :
    ∃ J, Rigid (chain x t ++ G) ((x,last x t)::D) (extendPrice G f a K) a b J := by
  let g := extendPrice G f a K
  let F := chain x t ++ G
  obtain ⟨u,pu⟩ := rowPath x t
  refine ⟨K + fare g u,?_⟩
  intro H serve
  have s : G⊆F := List.subset_append_right _ _
  have c : chain x t ⊆ F := List.subset_append_left _ _
  apply List.append_subset.mpr
  constructor
  · obtain ⟨w,path,subW,_⟩ := serve _ (.head _) u
      (pu.change (fun _ i => c (pu.subset i))) (Nat.le_add_left _ _)
    exact compel cl path subW
  apply old H
  intro d i l q h
  have u' : fare g l = fare f l := unchanged q.subset
  obtain ⟨w,path,_,cost⟩ := serve d (.tail _ i) l
    (q.change (fun _ j => s (q.subset j))) (Nat.le_trans (Nat.le_trans (Nat.le_of_eq u') h) (Nat.le_add_right _ _))
  rw [show fare (extendPrice G f a K) l = fare f l from u'] at cost
  have subW := cheap hb (Nat.le_trans cost (Nat.mul_le_mul_left a h))
  rw [unchanged subW] at cost
  exact ⟨w,path,subW,cost⟩

end Bridge.Clean.Stretch
