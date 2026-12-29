import OptimalInner.Original
import Mathlib.Data.Finset.Max

/-! Cut the original simple path at every source time. The payment
argument treats a terminal same-copy tail separately from crossings. -/
namespace OptimalInner
namespace Cuts
variable {V : Type} (source : V → Prop) (π : ℕ → V) (n : ℕ)

def Piece (i j : ℕ) :=
  i < j ∧ j ≤ n ∧ source (π i) ∧ source (π j) ∧ ∀ t, i < t → t < j → ¬source (π t)

theorem locate (start : source (π 0)) (stop : source (π n)) {u : ℕ} (hu : u < n) :
    ∃ i j, Piece source π n i j ∧ i ≤ u ∧ u < j := by
  classical
  let L := (Finset.range (u+1)).filter (fun t => source (π t))
  let R := (Finset.Ioc u n).filter (fun t => source (π t))
  have hl : L.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),start⟩⟩
  have hr : R.Nonempty := ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hu,le_rfl⟩,stop⟩⟩
  obtain ⟨hi,si⟩ := Finset.mem_filter.mp (L.max'_mem hl)
  obtain ⟨hj,sj⟩ := Finset.mem_filter.mp (R.min'_mem hr)
  have i := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  obtain ⟨j,b⟩ := Finset.mem_Ioc.mp hj
  refine ⟨_,_,⟨i.trans_lt j,b,si,sj,?_⟩,i,j⟩
  intro t lt gt src
  by_cases small : t ≤ u
  · exact lt.not_ge (Finset.le_max' L t (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),src⟩))
  · exact gt.not_ge (Finset.min'_le R t (Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨by omega,gt.le.trans b⟩,src⟩))

theorem unique {i j k l u : ℕ} (one : Piece source π n i j) (two : Piece source π n k l)
    (a : i ≤ u) (b : u < j) (c : k ≤ u) (d : u < l) : i = k ∧ j = l := by
  obtain ⟨-,_,si,sj,m⟩ := one
  obtain ⟨-,_,sk,sl,o⟩ := two
  exact ⟨le_antisymm (le_of_not_gt fun h => o _ h (a.trans_lt d) si)
    (le_of_not_gt fun h => m _ h (c.trans_lt b) sk),
    le_antisymm (le_of_not_gt fun h => m _ (a.trans_lt d) h sl)
      (le_of_not_gt fun h => o _ (c.trans_lt b) h sj)⟩

theorem claim_7_2 {R : V → V → Prop} (walk : Runs R π n)
    (simple : ∀ i ≤ n, ∀ j ≤ n, π i = π j → i = j)
    (start : source (π 0)) (stop : source (π n)) :
    (∀ u < n, ∃! ij : ℕ × ℕ, Piece source π n ij.1 ij.2 ∧ ij.1 ≤ u ∧ u < ij.2) ∧
    (∀ i j, Piece source π n i j → Travel R (π i) (π j) (j-i)) ∧
    ∀ i j k l, Piece source π n i j → Piece source π n k l → (i,j) ≠ (k,l) →
      ∀ x y, i < x → x < j → k < y → y < l → π x ≠ π y := by
  refine ⟨?_,?_,?_⟩
  · intro u hu
    obtain ⟨i,j,w,lo,hi⟩ := locate source π n start stop hu
    refine ⟨(i,j),⟨w,lo,hi⟩,?_⟩
    rintro ⟨k,l⟩ ⟨z,a,b⟩
    obtain ⟨h,g⟩ := unique source π n z w a b lo hi
    exact Prod.ext h g
  · intro i j p
    have w := Travel.slice walk i (j-i) (by rw [Nat.add_sub_of_le p.1.le]; exact p.2.1)
    rwa [Nat.add_sub_of_le p.1.le] at w
  · intro i j k l w z diff x y ix xj ky yl eq
    have e := simple x (xj.le.trans w.2.1) y (yl.le.trans z.2.1) eq
    subst y
    obtain ⟨h,g⟩ := unique source π n w z ix.le xj ky.le yl
    exact diff (Prod.ext h g)

end Cuts

namespace Obstacle
open Outer Stripe Pipe Product
variable {m ν f d ψ k b l n : ℕ} {a r c h : ℤ} (A : Assignment m ν c h)
variable {p : Label} {s : Saved m ν} {g : Good m ν f d ψ a r c h}

theorem arrival (d : ℕ) (p : Label) (e : Arc) :
    ¬ready A d p (send A d e) ∧
    (ready A d p (receive A d e) ↔ (A.port e.2).1 = (A.port p.2.1).1) := by
  constructor
  · rintro ⟨j,eq⟩
    simp [send,root,Attach.port] at eq
  · constructor
    · rintro ⟨j,eq⟩
      have pair : A.port e.2 = ((A.port p.2.1).1,j) := Attach.port_inj d false eq
      have first := congrArg Prod.fst pair
      exact first
    · intro eq
      refine ⟨(A.port e.2).2,?_⟩
      change Attach.port d false (A.port e.2) = _
      rw [← eq]

theorem original_7_18 (hp : p ∈ family a r (labels c h))
    (le : k+1 ≤ steps a r p)
    (t : SectionsOf A g s p k b l n) (e : ℕ → Arc)
    (forward : ∀ j < b, e j ∈ arcs a r (labels c h) ∧
      t.leave j = send A d (e j) ∧ t.enter (j+1) = receive A d (e j) ∧
      (A.port (e j).2).1 = (A.port p.2.1).1)
    (new : ∃ j < b, MissingArc p k (e j)) :
    k*(Attach.length m ν f d+ψ)+ψ ≤ n := by
  apply claim_7_18 A hp t
  · rintro (_|j) hj
    · exact first_ready A hp t
    · rw [(forward j hj).2.2.1]
      exact (arrival A d p (e j)).2.mpr (forward j hj).2.2.2
  · obtain ⟨j,hj,miss⟩ := new
    obtain ⟨he,hs,hr,-⟩ := forward j hj
    apply other_changed A t
    refine ⟨j,hj,?_⟩
    intro i hi
    rintro ⟨hx,hy⟩
    rw [hs] at hx
    rw [hr] at hy
    have inj : Set.InjOn endpointsOf (arcs a r (labels c h) : Set Arc) :=
      Finset.card_image_iff.mp (count_undirected g.rp g.large g.dirs)
    apply miss i hi
    apply inj he (arc_iff.mpr ⟨p,hp,i+1,by omega,rfl⟩)
    change endpointsOf (e j) = ({atV p (i+1),atV p (i+1+1)} : Finset Vertex)
    rw [← hx,← hy]
    rfl

end Obstacle
end OptimalInner
