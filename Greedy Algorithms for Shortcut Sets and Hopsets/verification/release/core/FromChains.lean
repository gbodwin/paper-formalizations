import Results
import Demands
import SampleGap
namespace ShortcutRAM.Pre
open GreedyShortcuts DirectedPaths ChainFirst Cache FiniteDistanceDP
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {m : Mem} {l : ℕ} {T : ChainDistance.Context (Fin c.n) (Fin l)}
variable {H : Finset (Fin c.n × Fin c.n)}


structure Packed (c : Config) {l : ℕ} (T : ChainDistance.Context (Fin c.n) (Fin l)) : Prop where
  graph_eq : T.G = graph c
  count : slots c = l
  lens : ∀ d : Fin l, size c d.val = (T.chains d).length
  items : ∀ d : Fin l, ∀ j : Fin (T.chains d).length,
    item c d.val j.val = ((T.chains d).node j).val

theorem Packed.ranges (P : Packed c T) (ok : Valid c) (hn : 8 ≤ c.n) : RangeOK c := by
  constructor
  · unfold slots
    rw [(prepared (space c) ok hn).2.2.1]
    exact (best_spec _ _).1
  · intro d hd
    rw [P.count] at hd
    rw [P.lens ⟨d,hd⟩]
    simpa using (T.chains ⟨d,hd⟩).length_le
  · intro d hd j hj
    rw [P.count] at hd
    rw [P.lens ⟨d,hd⟩] at hj
    rw [P.items ⟨d,hd⟩ ⟨j,hj⟩]
    exact Fin.isLt _

theorem Packed.hit (P : Packed c T) (ok : Valid c) (hn : 8 ≤ c.n)
    (s : Fin c.n) (d : Fin l) (j : Fin (T.chains d).length) :
    mark c (start c) s.val (item c d.val j.val) ↔ j ∈ reachableIndices T.chains s d := by
  classical
  rw [P.items d j,(prepared (space c) ok hn).1 _ s.isLt _ (Fin.isLt _),walk_iff]
  simp only [reachableIndices,Finset.mem_filter,Finset.mem_univ,true_and,P.graph_eq]

theorem Packed.demand (P : Packed c T) (ok : Valid c) (hn : 8 ≤ c.n)
    (s t : Fin c.n) : Important c (start c) s.val t.val ↔ (s,t) ∈ T.important := by
  classical
  rw [scan_demands (space c) (P.ranges ok hn) _ s.isLt _ t.isLt,P.count]
  constructor
  · rintro ⟨a,ha,z,hz,⟨prev,hit⟩,out⟩
    let d : Fin l := ⟨a,ha⟩
    rw [P.lens d] at hz
    let j : Fin (T.chains d).length := ⟨z,hz⟩
    let S := reachableIndices T.chains s d
    have mem : j ∈ S := (P.hit ok hn s d j).mp hit
    have ne : S.Nonempty := ⟨j,mem⟩
    have eq : S.min' ne = j := by
      apply le_antisymm (Finset.min'_le _ _ mem)
      by_contra h
      exact prev _ (lt_of_not_ge h) ((P.hit ok hn s d _).mpr (Finset.min'_mem _ ne))
    refine Finset.mem_image.mpr ⟨(s,d),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,Prod.ext rfl ?_⟩
    change entry T.chains s d = t
    rw [entry,dite_eq_left ne,eq]
    exact Fin.ext ((P.items d j).symm.trans out)
  · intro mem
    obtain ⟨⟨a,d⟩,actv,e⟩ := Finset.mem_image.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    let S := reachableIndices T.chains a d
    have ne : S.Nonempty := (Finset.mem_filter.mp actv).2
    let j := S.min' ne
    refine ⟨d.val,d.isLt,j.val,?_,⟨?_,(P.hit ok hn a d j).mpr (Finset.min'_mem S ne)⟩,?_⟩
    · rw [P.lens]; exact j.isLt
    · intro z hz hit
      let i : Fin (T.chains d).length := ⟨z,hz.trans j.isLt⟩
      have le : j ≤ i := Finset.min'_le _ _ ((P.hit ok hn a d i).mp hit)
      exact (not_lt_of_ge le) hz
    · rw [entry,dite_eq_left ne]; exact P.items d j

theorem Packed.layout (P : Packed c T) (ok : Valid c) (hn : 8 ≤ c.n)
    (colors : ∀ v : Fin c.n, word c (rd (start c) 10 v.val) = code (label T.chains v))
    (edges : ∀ u v : Fin c.n, rd (start c) 13 (u.val*c.n+v.val) ≠ 0 ↔ (u,v) ∈ T.base) :
    Layout c T (start c) ∅ :=
  ⟨P.graph_eq,Finset.empty_subset _,colors,P.demand ok hn,by simpa only [Finset.union_empty] using edges⟩

theorem from_chains (ok : Valid c) (hn : 8 ≤ c.n) (P : Packed c T)
    (colors : ∀ v : Fin c.n, word c (rd (start c) 10 v.val) = code (label T.chains v))
    (edges : ∀ u v : Fin c.n, rd (start c) 13 (u.val*c.n+v.val) ≠ 0 ↔ (u,v) ∈ T.base)
    (covering : ChainCover.IsCover T (c.n/l)) :
    let J := supply c (passes c)
    (run c.n c.input).2 ≤ 20*c.input.size+2^147*c.n^5 ∧
    (∀ a b : Fin c.n, printed c a.val b.val ↔ (a,b) ∈ J) ∧
    J ⊆ candidates T.G ∧ J.card ≤ T.K*c.n+2^130*c.n+2 ∧
    T.stopped (Nat.nthRoot 3 c.n) J ∧
    (∀ s t, Reachable (DirectedPaths.augment T.G J) s t ↔ Reachable T.G s t) ∧
    ∀ s t, Reachable T.G s t →
      hopDist (DirectedPaths.augment T.G J) s t ≤ 7*Nat.nthRoot 3 c.n+4 := by
  apply result ok hn (P.layout ok hn colors edges) P.count.symm.le
  change ChainCover.IsCover T (c.n/slots c)
  rw [P.count]
  exact covering
end ShortcutRAM.Pre
