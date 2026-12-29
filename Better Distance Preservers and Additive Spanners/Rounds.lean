import SplitRun
namespace Better.Greedy
open Finset Delete
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {π : Table G} {P : Arcs V} {k : ℕ}

theorem presentation (G : SimpleGraph V) : ∃ es : List (Sym2 V), graph es.toFinset = G := by
  classical
  refine ⟨G.edgeSet.toFinset.toList,?_⟩
  ext x y
  change (x ≠ y ∧ s(x,y) ∈ G.edgeSet.toFinset.toList.toFinset) ↔ G.Adj x y
  simp only [Finset.toList_toFinset,Set.mem_toFinset,SimpleGraph.mem_edgeSet]
  exact ⟨And.right,fun a => ⟨a.ne,a⟩⟩

/-- Keep the original repeat guard for active steps and permit stopping
up to average degree 8k. The last two indices count rounds and the sum
of the numbers of distinct split demands submitted to deletion. -/
inductive Run (π : Table G) (k : ℕ) : Arcs V → SimpleGraph V → ℕ → ℕ → Prop
  | stop {P : Arcs V} (small : (rest π P).edgeSet.ncard ≤ 4 * Fintype.card V * k) :
      Run π k P (rest π P) 0 0
  | next {P : Arcs V} {H : SimpleGraph V} {r a : ℕ} (active : Fintype.card V * k < 2 * (rest π P).edgeSet.ncard)
      (b : Batch π P k) (es : List (Sym2 V)) (order : graph es.toFinset = G)
      (tail : Run π k (P \ b.Q) H r a) :
      Run π k P (H ⊔ b.buy es) (r+1) (a+b.splitPairs.card)

/-- Explicit prescription of edge order at each residual set. -/
inductive Scheduled (π : Table G) (k : ℕ) (order : Arcs V → List (Sym2 V)) :
    Arcs V → SimpleGraph V → ℕ → ℕ → Prop
  | stop {P : Arcs V} (small : (rest π P).edgeSet.ncard ≤ 4 * Fintype.card V * k) :
      Scheduled π k order P (rest π P) 0 0
  | next {P : Arcs V} {H : SimpleGraph V} {r a : ℕ} (large : 4 * Fintype.card V * k < (rest π P).edgeSet.ncard)
      (b : Batch π P k) (near : Heavy (used π P) b.S k)
      (tail : Scheduled π k order (P \ b.Q) H r a) :
      Scheduled π k order P (H ⊔ b.buy (order P)) (r+1) (a+b.splitPairs.card)

theorem schedule (π : Table G) (pos : 0 < k) (order : Arcs V → List (Sym2 V)) (P : Arcs V) :
    ∃ H r a, Scheduled π k order P H r a := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases small : (rest π P).edgeSet.ncard ≤ 4 * Fintype.card V * k
    · exact ⟨_,_,_,.stop small⟩
    obtain ⟨b,near⟩ := select (lt_of_not_ge small)
    have non : b.Q.Nonempty := card_pos.mp (by rw [b.sq];exact pow_pos pos _)
    obtain ⟨H,r,a,tail⟩ := ih _ (sdiff_ssubset b.sub non)
    exact ⟨_,_,_,.next (lt_of_not_ge small) b near tail⟩

theorem Scheduled.run {order : Arcs V → List (Sym2 V)}
    (ok : ∀ R, graph (order R).toFinset = G) {H : SimpleGraph V} {r a : ℕ}
    (s : Scheduled π k order P H r a) : Run π k P H r a := by
  induction s with
  | stop small => exact .stop small
  | next large b _ _ ih =>
    rw [Nat.mul_assoc] at large
    exact .next (by omega) b _ (ok _) ih

theorem runnable (π : Table G) (pos : 0 < k) (P : Arcs V) :
    ∃ H r a, Run π k P H r a := by
  obtain ⟨es,ok⟩ := presentation G
  obtain ⟨H,r,a,s⟩ := schedule π pos (fun _ => es) P
  exact ⟨H,r,a,s.run (fun _ => ok)⟩
end Better.Greedy
