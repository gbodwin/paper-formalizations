import RestorableShortestPaths.CoreMean

/-!
# A common reduction from private-tape preservers to additive spanners

First draw the center flags. Every fixed sample meeting the published
quota has a conditional preserver guarantee on the next tape. Both
the high-probability and the expectation conclusions refer to exactly
the same joined graph, with no conditioning in the expectation.
-/

namespace RestorableShortestPaths.Distributed.Additive

open Truncated Sample Local

variable {n b c f K : Nat} {G : Graph (Fin n)} {P : Neighbors n}
  {C : Finset (Fin n)} {E : Finset (Arc (Fin n))} {a : Notices n}
  {α : Type} [Fintype α]

def keep (P : Neighbors n) (C : Finset (Fin n)) (f : Nat) (a : Notices n) (x y : Fin n) : Bool :=
  acknowledge P a x y || short (P x) (bit C) f || short (P y) (bit C) f || bit C x || bit C y

def Published (G : Graph (Fin n)) (P : Neighbors n) (C : Finset (Fin n))
    (b c f K : Nat) (E : Finset (Arc (Fin n))) (a : Notices n) : Prop :=
  let H := assembled P C f E
  Spanner G H f 4 ∧
    (edges H).card^(b+1) ≤
      (budget b c f K * coverLog n c * 2^(b+1))^(b+1) * n^(2*(b+1)-1) ∧
    ∀ x y, G.adj x y → (keep P C f a x y = true ↔ H.adj x y)

theorem publish (hn : 2 ≤ n) (hp : Input G P) (hb : 0 < b)
    (hc : SuitableCenters G f b c C) (he : Result G C f (quota n b c) b K E)
    (ha : Known P a E) : Published G P C b c f K E a := by
  refine ⟨spanner hp he.1,?_,?_⟩
  · have hm := preserver_edges hn hb he.2
    have ht := (join_count hp hc.enough (graphOf E)).trans ((Nat.add_le_add_right hm _).trans
      (attached_edges hn hb c f K))
    simpa only [Nat.mul_one,assembled] using (scaled hn b).edges ht
  · intro x y hxy
    simp only [keep,assembled,Graph.join,Bool.or_eq_true,ha x y,endpoint_rule hp hxy,or_assoc]

def Joint (G : Graph (Fin n)) (P : Neighbors n) (b c f K : Nat)
    (E : Coin n b × α → Finset (Arc (Fin n))) (a : Coin n b × α → Notices n)
    (cert : Coin n b × α → Prop) : Prop :=
  Usually n (c+1) (fun z => cert z ∧ Published G P (centers z.1) b c f K (E z) (a z)) ∧
    Expected b c f K (fun z => assembled P (centers z.1) f (E z))

theorem joint (hn : 2 ≤ n) (hp : Input G P) (hb : 0 < b) (hf : f ≤ 3)
    (E : Coin n b × α → Finset (Arc (Fin n))) (a : Coin n b × α → Notices n)
    (cert : Coin n b × α → Prop)
    (hc : ∀ t : Coin n b, (centers t).card ≤ quota n b c →
      Usually n (c+2) (fun z : α => cert (t,z) ∧
        Result G (centers t) f (quota n b c) b K (E (t,z)) ∧ Known P (a (t,z)) (E (t,z)))) :
    Joint G P b c f K E a cert := by
  have hu : Usually n (c+1) (fun z : Coin n b × α =>
      SuitableCenters G f b c (centers z.1) ∧ cert z ∧
        Result G (centers z.1) f (quota n b c) b K (E z) ∧ Known P (a z) (E z)) := by
    apply Usually.product hn (centers_often G hn hf b c)
    intro t ht
    exact (hc t ht.1).mono (fun _ hz => ⟨ht,hz⟩)
  exact ⟨hu.mono (fun _ hz => ⟨hz.2.1,publish hn hp hb hz.1 hz.2.2.1 hz.2.2.2⟩),
    expected hn hp hb E (hu.mono (fun _ hz => ⟨hz.1.1,hz.2.2.1⟩))⟩

end RestorableShortestPaths.Distributed.Additive
