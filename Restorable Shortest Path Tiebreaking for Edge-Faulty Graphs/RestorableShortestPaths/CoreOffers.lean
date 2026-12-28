import RestorableShortestPaths.CoreAnchors
import RestorableShortestPaths.CoreIntervals

/-!
# Exact interval offers for a single pair

An oriented edge x → y offers d(s,x)+1+d(t,y) at indices from the
s-side pivot of x through the last index strictly before the t-side
pivot of y. Edges with both endpoints on the reference path are skipped.
The proof applies to *any* two shortest-path trees. They need not select
the same path between the roots.
-/

namespace RestorableShortestPaths.Replacement

open Interval

universe u

variable {V : Type u} {G : Graph V} {s t x y u v : V} {p q l r A : Route V}
  {M N : V → Option Mark} {m n : Mark} {i d D : Nat} {o : Offer}

def ArcList (G : Graph V) (A : Route V) : Prop := ∀ x y, (x,y) ∈ A ↔ G.adj x y

def candidate (D : Nat) (M N : V → Option Mark) (a : Arc V) : Option Offer :=
  match M a.1, N a.2 with
  | some m, some n =>
    if m.pivot = m.dist ∧ n.pivot = n.dist then none
    else some ⟨m.pivot,D - n.pivot,m.dist + 1 + n.dist⟩
  | _, _ => none

def offers (D : Nat) (M N : V → Option Mark) (A : Route V) : List Offer :=
  A.filterMap (candidate D M N)

theorem offers_length (D : Nat) (M N : V → Option Mark) (A : Route V) :
    (offers D M N A).length ≤ A.length := List.length_filterMap_le _ _

private theorem candidate_iff :
    candidate D M N (x,y) = some o ↔
      ∃ m n, M x = some m ∧ N y = some n ∧ ¬(m.pivot = m.dist ∧ n.pivot = n.dist) ∧
        o = ⟨m.pivot,D-n.pivot,m.dist+1+n.dist⟩ := by
  cases h₁ : M x <;> cases h₂ : N y <;> simp [candidate,h₁,h₂]
  exact fun _ => eq_comm

private theorem slot_vertices (hp : Shortest G s t (l ++ (u,v)::r)) :
    On t (l ++ (u,v)::r) u ∧ On t (l ++ (u,v)::r) v :=
  hp.walk.arc_ends (List.mem_append_right l List.mem_cons_self)

private theorem sound (hp : Shortest G s t (l ++ (u,v)::r))
    (hM : Correct G (On t (l ++ (u,v)::r)) s M)
    (hN : Correct G (On t (l ++ (u,v)::r)) t N)
    (hA : ArcList G A) (ho : o ∈ offers (l ++ (u,v)::r).length M N A)
    (hh : o.applies l.length d) :
    ∃ q, Walk (G.delete (u,v)) s t q ∧ q.length ≤ d := by
  obtain ⟨⟨x,y⟩,ha,hcand⟩ := List.mem_filterMap.mp ho
  obtain ⟨m,n,hx,hy,hoff,rfl⟩ := candidate_iff.mp hcand
  have hm := hM.sound hx
  have hn := hN.sound hy
  obtain ⟨hu,hv⟩ := slot_vertices hp
  obtain ⟨hsu,_,hvt,hsv,hut⟩ := hp.slot
  obtain ⟨h₁,h₂,h₃⟩ := hh
  simp only [List.length_append,List.length_cons] at h₁ h₂ h₃
  have hfree : ¬ SameEdge (u,v) (x,y) := by
    intro he
    apply hoff
    rw [hm.at_pivot,hn.at_pivot]
    rcases he with he | he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨hu,hv⟩
    · change (x,y) = (v,u) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨hv,hu⟩
  obtain ⟨a,hw,hlen⟩ := hm.usable hsu hsv hu hv h₁ (by simp; omega)
  obtain ⟨b,hw',hlen'⟩ := hn.usable hut.reverse hvt.reverse hu hv
    (by rw [rev_length,List.length_cons]; omega) (by rw [rev_length]; omega)
  have ha' : (G.delete (u,v)).adj x y := ⟨(hA x y).mp ha,hfree⟩
  refine ⟨_,hw.append (.cons ha' hw'.reverse),?_⟩
  rw [List.length_append,List.length_cons,rev_length]
  omega

/-- A surviving crossing edge cannot have both endpoints marked as
reference vertices: the hop inequalities force those endpoints to be
precisely the endpoints of the deleted edge, in order. -/
private theorem crossing_off (hp : Shortest G s t (l ++ (u,v)::r))
    (hm : Witness G (On t (l ++ (u,v)::r)) s x m)
    (hn : Witness G (On t (l ++ (u,v)::r)) t y n)
    (ha : (G.delete (u,v)).adj x y)
    (h₁ : m.pivot ≤ l.length) (h₂ : n.pivot ≤ r.length) :
    ¬(m.pivot = m.dist ∧ n.pivot = n.dist) := by
  rintro ⟨h₃,h₄⟩
  obtain ⟨a,hx,hda⟩ := hm.shortest
  obtain ⟨b,hy,hdb⟩ := hn.shortest
  have hmin := hp.min _ (hx.walk.append (.cons ha.1 hy.walk.reverse))
  simp only [List.length_append,List.length_cons,rev_length] at hmin
  obtain ⟨hu,hv⟩ := slot_vertices hp
  have hxu := hp.unique_level (hm.at_pivot.mp h₃) hu hx hp.slot.1 (by omega)
  have hyv := hp.unique_level_right (hn.at_pivot.mp h₄) hv hy hp.slot.2.2.1.reverse
    (by rw [rev_length]; omega)
  exact ha.2 (Or.inl (by rw [hxu,hyv]))

private theorem complete (hp : Shortest G s t (l ++ (u,v)::r))
    (hM : Correct G (On t (l ++ (u,v)::r)) s M)
    (hN : Correct G (On t (l ++ (u,v)::r)) t N)
    (hA : ArcList G A) (hw : Walk (G.delete (u,v)) s t q) (hq : q.length ≤ d) :
    ∃ o ∈ offers (l ++ (u,v)::r).length M N A, o.applies l.length d := by
  let B (x : V) := ∃ n, N x = some n ∧ r.length < n.pivot
  have hstart : B s := by
    obtain ⟨n,hns⟩ := hN.complete hp.walk.reverse.reach
    have hn := hN.sound hns
    refine ⟨n,hns,?_⟩
    rw [hn.at_pivot.mpr hp.walk.start_mem,hn.dist hp.reverse,rev_length,List.length_append,
      List.length_cons]
    omega
  have hend : ¬ B t := by
    rintro ⟨n,hnt,hlt⟩
    have hn := hN.sound hnt
    have hmem : On t (l ++ (u,v)::r) t := List.mem_append_right _ List.mem_cons_self
    rw [hn.at_pivot.mpr hmem,hn.dist (.nil t),List.length_nil] at hlt
    omega
  obtain ⟨x,y,a,b,rfl,ha,hxy,hb,⟨k,hkx,hk⟩,hny⟩ := hw.crossing B hstart hend
  obtain ⟨m,hmx⟩ := hM.complete ha.of_delete.1.reach
  obtain ⟨n,hny'⟩ := hN.complete hb.reverse.of_delete.1.reach
  have hm := hM.sound hmx
  have hn := hN.sound hny'
  have h₁ : m.pivot ≤ l.length := by
    have hh := Witness.order hp hm (hN.sound hkx)
    rw [List.length_append,List.length_cons] at hh
    omega
  have h₂ : n.pivot ≤ r.length := Nat.le_of_not_lt (fun h => hny ⟨n,hny',h⟩)
  have hoff := crossing_off hp hm hn hxy h₁ h₂
  let o : Offer := ⟨m.pivot,(l ++ (u,v)::r).length - n.pivot,m.dist + 1 + n.dist⟩
  have ho : o ∈ offers (l ++ (u,v)::r).length M N A :=
    List.mem_filterMap.mpr ⟨(x,y),(hA x y).mpr hxy.1,
      candidate_iff.mpr ⟨m,n,hmx,hny',hoff,rfl⟩⟩
  refine ⟨o,ho,h₁,?_,?_⟩
  · dsimp only [o]
    rw [List.length_append,List.length_cons]
    omega
  · obtain ⟨_,hs,hd⟩ := hm.shortest
    obtain ⟨_,ht,hd'⟩ := hn.shortest
    have hleft := hs.min _ ha.of_delete.1
    have hright := ht.min _ hb.reverse.of_delete.1
    rw [rev_length] at hright
    rw [List.length_append,List.length_cons] at hq
    dsimp only [o]
    omega

theorem hit_distance : Hit (distance G s t) d ↔ ∃ q, Walk G s t q ∧ q.length ≤ d := by
  by_cases hr : Reach G s t
  · obtain ⟨p,hp⟩ := hr.shortest
    rw [hp.distance,hit_some]
    exact ⟨fun h => ⟨p,hp.walk,h⟩,fun ⟨_,hw,hl⟩ => (hp.min _ hw).trans hl⟩
  · rw [distance_unreachable hr]
    exact ⟨fun h => False.elim (hit_none h),fun ⟨_,hw,_⟩ => False.elim (hr hw.reach)⟩

theorem index_answer (hp : Shortest G s t (l ++ (u,v)::r))
    (hM : Correct G (On t (l ++ (u,v)::r)) s M)
    (hN : Correct G (On t (l ++ (u,v)::r)) t N)
    (hA : ArcList G A) (h : Nat) (hi : l.length < 2^h) :
    lookup h 0 (build h (offers (l ++ (u,v)::r).length M N A)).1 l.length =
      distance (G.delete (u,v)) s t := by
  apply hit_ext
  intro d
  rw [lookup_build _ _ _ _ hi,hit_distance]
  exact ⟨fun ⟨_,ho,hh⟩ => sound hp hM hN hA ho hh,
    fun ⟨_,hw,hq⟩ => complete hp hM hN hA hw hq⟩

end RestorableShortestPaths.Replacement
