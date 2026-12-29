import Better.Paths
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Chebyshev

namespace Better
open Finset
variable {V : Type*} {G H P : Arcs V}
abbrev Demand (G P : Arcs V) := {p // p ∈ P ∧ Reach G p.1 p.2}

structure Route (G H : Arcs V) (p : V × V) where
  n : ℕ
  w : Walk H p.1 p.2 n
  sh : Short G p.1 p.2 n

abbrev Routing (G H P : Arcs V) := (p : Demand G P) → Route G H p.val

/-- The incoming arc is forced even when an alternative prefix is allowed.
The index is the position of the tail on the chosen route. -/
structure Label (R : Routing G H P) (e : ↥H) where
  d : Demand G P
  i : ℕ
  lt : i < (R d).n
  tail : (R d).w.atV i = e.val.1
  head : (R d).w.atV (i+1) = e.val.2
  force : ∀ a, (a,e.val.2) ∈ H → Walk H d.val.1 a i → a = e.val.1

/-- Minimality is over directed subgraphs. Symmetrization is deferred until the end. -/
theorem labelled (G P : Arcs V) :
    ∃ H ⊆ G, Preserves G H P ∧ ∃ R : Routing G H P, Nonempty ((e : ↥H) → Label R e) := by
  classical
  let A := G.powerset.filter (fun K => Preserves G K P)
  have hg : G ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    fun _ _ hr => exists_short hr⟩
  obtain ⟨H,hm,hmin⟩ := exists_min_image A card ⟨G,hg⟩
  obtain ⟨hs,hp⟩ := mem_filter.mp hm
  have le := mem_powerset.mp hs
  have rout (p : Demand G P) : Nonempty (Route G H p.val) := by
    obtain ⟨n,sh,⟨w⟩⟩ := hp _ p.property.1 p.property.2
    exact ⟨⟨n,w,sh⟩⟩
  let R : Routing G H P := fun p => Classical.choice (rout p)
  refine ⟨H,le,hp,R,⟨fun e => Classical.choice ?_⟩⟩
  have bad : ¬ Preserves G (H.erase e.val) P := by
    intro hw
    exact (card_erase_lt_of_mem e.property).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) le),hw⟩))
  unfold Preserves at bad
  push Not at bad
  obtain ⟨p,hmP,hr,fail⟩ := bad
  let d : Demand G P := ⟨p,hmP,hr⟩
  let r := R d
  have useEdge (v : Walk H d.val.1 d.val.2 r.n) :
      ∃ i, i < r.n ∧ (v.atV i,v.atV (i+1)) = e.val := by
    by_contra! h
    apply (fail r.n r.sh).false
    exact ⟨v.atV,v.first,v.last,fun i hi => mem_erase.mpr ⟨h i hi,v.step i hi⟩⟩
  obtain ⟨i,hi,eq⟩ := useEdge r.w
  have hd : r.w.atV (i+1) = e.val.2 := congrArg Prod.snd eq
  refine ⟨⟨d,i,hi,congrArg Prod.fst eq,hd,?_⟩⟩
  intro a ha u
  have edge : (a,r.w.atV (i+1)) ∈ H := hd.symm ▸ ha
  let v := (u.join (Walk.one edge)).join (r.w.post (i+1) hi)
  have hlen : i+1+(r.n-(i+1)) = r.n := by omega
  have vat : v.atV i = a := by
    change (if i < i+1 then (u.join (Walk.one edge)).atV i else _) = _
    rw [ite_eq_left (by omega)]
    change (if i < i then _ else (Walk.one edge).atV (i-i)) = _
    rw [ite_eq_right (by omega), Nat.sub_self, Walk.first]
  have vend : v.atV (i+1) = e.val.2 := by
    change (if i+1 < i+1 then _ else r.w.atV (i+1+(i+1-(i+1)))) = _
    simpa using hd
  let v' : Walk H d.val.1 d.val.2 r.n :=
    ⟨v.atV,v.first,(congrArg v.atV hlen.symm).trans v.last,fun j hj => v.step j (by omega)⟩
  obtain ⟨j,hj,ej⟩ := useEdge v'
  have ij := v'.inj le r.sh hi (show j+1 ≤ r.n from hj)
    (vend.trans (congrArg Prod.snd ej).symm)
  have hij : j = i := by omega
  subst j
  exact vat.symm.trans (congrArg Prod.fst ej)
end Better

namespace Better.Label
variable {V : Type*} {G H P : Arcs V} {R : Routing G H P}
  {e f : ↥H} (l : Label R e) (k : Label R f)

def toTail : Walk H l.d.val.1 e.val.1 l.i :=
  l.tail ▸ (R l.d).w.pre l.i l.lt.le

def toHead : Walk H l.d.val.1 e.val.2 (l.i+1) :=
  l.head ▸ (R l.d).w.pre (l.i+1) l.lt

theorem shortest (le : H ⊆ G) : Short G l.d.val.1 e.val.2 (l.i+1) := by
  rw [← l.head]
  exact (R l.d).w.prefixShort le (R l.d).sh l.lt

theorem sameHead (le : H ⊆ G) (hs : l.d.val.1 = k.d.val.1) (hh : e.val.2 = f.val.2) :
    e = f := by
  have a := l.shortest le
  rw [hs,hh] at a
  have b := k.shortest le
  rw [← hs,← hh] at b
  have h1 := a (k.toHead.mono le)
  have h2 := b (l.toHead.mono le)
  have hi : k.i = l.i := by omega
  apply Subtype.ext
  refine Prod.ext ?_ hh
  apply Eq.symm
  apply l.force
  · rw [hh]
    exact f.property
  · rw [hs,← hi]
    exact k.toTail

theorem sameIndex (le : H ⊆ G) (hd : l.d = k.d) (hi : l.i = k.i) : e = f := by
  apply l.sameHead k le (by rw [hd])
  rw [← l.head,← k.head,hd,hi]

def between (hd : l.d = k.d) (lt : l.i < k.i) :
    Walk H e.val.2 f.val.1 (k.i-(l.i+1)) := by
  rw [← l.head,← k.tail,hd]
  exact (R k.d).w.portion _ _ lt k.lt.le

def across (hd : l.d = k.d) (lt : l.i ≤ k.i) :
    Walk H e.val.2 f.val.2 (k.i+1-(l.i+1)) := by
  rw [← l.head,← k.head,hd]
  exact (R k.d).w.portion _ _ (by omega) k.lt

/-- Splice a prefix from the first branching event into the path of the
second. Equal offsets give exactly the required length at the later tail. -/
theorem splice {u v : ↥H} (a : Label R u) (b : Label R v)
    (h₁ : e.val.2 = u.val.2) (h₂ : f.val.2 = v.val.2)
    (hd : l.d = k.d) (hs : a.d.val.1 = b.d.val.1)
    (lt : l.i < k.i) (off : a.i + k.i = b.i + l.i) : f = v := by
  apply Subtype.ext
  refine Prod.ext ?_ h₂
  apply b.force
  · rw [← h₂]
    exact f.property
  · have w := l.between k hd lt
    rw [h₁] at w
    have r := a.toHead.join w
    rw [hs,show a.i+1+(k.i-(l.i+1)) = b.i by omega] at r
    exact r
end Better.Label
