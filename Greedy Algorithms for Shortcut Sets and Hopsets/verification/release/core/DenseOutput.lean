import MarkedCover
import FromChains
import LabelAgreement

namespace ShortcutRAM.Dense
open GreedyShortcuts DirectedPaths ChainUnion ChainCoverFlow CanonicalSegments ChainCover
open Pre Cache
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {l : ℕ} {f : Flow (graph c) l l}

/-- The remaining two store-level refinements. Neither assumes any route,
size, disjointness, chain order, or uncovered-path postcondition. -/
structure Writes (R : Rows f) : Prop where
  width : slots c = l
  lengths : ∀ d : Fin l, size c d.val = (marks (R.units d)).length
  cells : ∀ d : Fin l, ∀ j : Fin (marks (R.units d)).length,
    item c d.val j.val = ((marks (R.units d)).get j).val

def EmitsBank (c : Config) := ∀ u v : Fin c.n,
  rd (start c) 13 (u.val*c.n+v.val) ≠ 0 ↔
    ∃ d < slots c, ∃ i j, Queue.emits c.n (size c d) (i,j) ∧
      item c d i = u.val ∧ item c d j = v.val

variable (ac : Acyclic (graph c)) (R : Rows f)
theorem packed_rows (w : Writes R) : Packed c (R.context ac) :=
  ⟨rfl,w.width,w.lengths,w.cells⟩

theorem emitted (w : Writes R) (b : EmitsBank c) (u v : Fin c.n) :
    rd (start c) 13 (u.val*c.n+v.val) ≠ 0 ↔ (u,v) ∈ (R.context ac).base := by
  rw [b u v,w.width]
  let T := R.context ac
  have P := packed_rows ac R w
  have exactEdge (d : Fin l) (i j : Fin (T.chains d).length) :
      (i,j) ∈ (T.witnesses d).edges ↔ Queue.emits c.n (T.chains d).length (i.val,j.val) := by
    have he := Queue.witness_exact _ _ (T.chains d).length_le i j
    conv at he => rhs; rw [Fintype.card_fin]
    exact he
  constructor
  · intro ha
    obtain ⟨z,hz,i,j,he,hi,hj⟩ := ha
    let d : Fin l := ⟨z,hz⟩
    change Queue.emits c.n (size c d.val) _ at he
    rw [P.lens d] at he
    have le : (T.chains d).length ≤ c.n := by simpa using (T.chains d).length_le
    have h := PathOutput.generate_forward _ ((Queue.emits_iff _ _ le _).mp he)
    let x : Fin (T.chains d).length := ⟨i,h.1.trans h.2⟩
    let y : Fin (T.chains d).length := ⟨j,h.2⟩
    have eq : ((T.chains d).node x,(T.chains d).node y) = (u,v) :=
      Prod.ext (Fin.ext ((P.items d x).symm.trans hi)) (Fin.ext ((P.items d y).symm.trans hj))
    exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨(x,y),(exactEdge d x y).mpr he,eq⟩⟩
  · intro h
    obtain ⟨d,_,he⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨x,y⟩,hxy,eq⟩ := Finset.mem_image.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨d.val,d.isLt,x.val,y.val,?_,P.items d x,P.items d y⟩
    rw [P.lens d]
    exact (exactEdge d x y).mp hxy

theorem output (ok : Valid c) (hn : 8 ≤ c.n) (pos : 0 < l)
    (price : Vertex (Fin c.n) → ℤ) (dual : f.PriceCertificate price)
    (w : Writes R) (b : EmitsBank c) :
    let J := supply c (passes c)
    (run c.n c.input).2 ≤ 20*c.input.size+2^147*c.n^5 ∧
    (∀ a b : Fin c.n, printed c a.val b.val ↔ (a,b) ∈ J) ∧
    J ⊆ candidates (graph c) ∧ J.card ≤ Queue.rate c.n*c.n+2^130*c.n+2 ∧
    (R.context ac).stopped (Nat.nthRoot 3 c.n) J ∧
    (∀ s t, Reachable (DirectedPaths.augment (graph c) J) s t ↔ Reachable (graph c) s t) ∧
    ∀ s t, Reachable (graph c) s t →
      hopDist (DirectedPaths.augment (graph c) J) s t ≤ 7*Nat.nthRoot 3 c.n+4 := by
  have P := packed_rows ac R w
  let T := R.context ac
  have h := R.covers ac pos price dual
  rw [Fintype.card_fin] at h
  have res := from_chains ok hn P
    (label_agreement (space c) (P.ranges ok hn) T.chains T.disjoint P.count P.lens P.items)
    (emitted ac R w b) h
  have eq : T.K = Queue.rate c.n := congrArg Queue.rate (Fintype.card_fin _)
  change (R.context ac).K = _ at eq
  simp only [eq] at res
  exact res
end ShortcutRAM.Dense
