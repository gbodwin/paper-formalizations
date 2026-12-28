import RestorableShortestPaths.Application36
import RestorableShortestPaths.CausalLayer

/-! Independent external consumer for the 3fa92a0 application tests.
No replacement algorithms or modified hypotheses. -/
namespace AuditChecks
open RestorableShortestPaths Distributed Local Schedule Schedule36 Parameters Discovery Truncated

variable {n m b : Nat} {G : Graph (Fin n)} {P : Neighbors n}
  {edge : Fin m → Arc (Fin n)} {ids : Fin n → Nat}

theorem local_input (v i : Fin n) (net net' : Inputs n) (mark mark' : Fin n → Bool)
    (hp : net v = net' v) (hm : mark v = mark' v)
    (t : Nat) (r : Row n) (q q' : Fin n → Option (Fin (alphabet n b)))
    (hq : ∀ z ∈ net v, q z.1 = q' z.1) :
    (jobs net b mark).start i v = (jobs net' b mark').start i v ∧
    (∀ u, (jobs net b mark).send i t v u r = (jobs net' b mark').send i t v u r) ∧
    (jobs net b mark).update i t v r q = (jobs net' b mark').update i t v r q' := by
  refine ⟨by simp [jobs,hm],fun _ => rfl,?_⟩
  simp only [jobs,← hp]
  apply advance_local
  intro p h
  rw [hq p h]

theorem no_source {w : Arc (Fin n) → Int} {π : Scheme (Fin n)} {net : Inputs n}
    {A : Padding.Flood.Ports n} (hg : Generated G w π) (hn : Incoming G w net)
    (hf : Fits G w π b) (ha : ∀ v u, u ∈ A v ↔ G.adj v u) (u v : Fin n) (d : Nat) :
    (∑ i, (Private.trace (jobs net b (fun _ => false)) A d u v i).card) = 0 := by
  simpa using load hg hn hf ha ∅ u v d

theorem scaled_tree {w : Arc (Fin n) → Int} {π : Scheme (Fin n)} {net : Inputs n} {d : Nat}
    (hg : Generated G w π) (hn : Incoming G w net)
    (hw : ∀ e, G.adj e.1 e.2 → 0 ≤ w e ∧ w e < (2 : Int)^b) (hd : Diameter G d)
    (s : Fin n) :
    live net (b + ell n) {s} d = reference G w π {s} ∧
    (∀ x K, (sentSlots net (b + ell n) {s} x K).card ≤ 1) ∧
    (∀ p : Packet n (b + ell n), (wire p).length ≤ 2*n.log2+4+(b + ell n)) := by
  obtain ⟨h,_,h',h''⟩ := lemma34 hg hn (scaled_fits hg b hw) hd s
  exact ⟨h d le_rfl,h',h''⟩

/-- Pass the actual elected bound and the actual source count to the product event. -/
theorem same_parameters [NeZero n] {D w : Nat}
    (h : Presentation G (List.ofFn edge)) (hp : Input G P) (hc : Connected G)
    (hd : Diameter G D) (hn : 2 ≤ n) (hD : D ≤ n) (hi : Function.Injective ids)
    (hw : ∀ x, ids x < 2^w) (hw' : 0 < w) (S : Finset (Fin n)) (c : Nat) :
    ∃ i o, Elected G P ids D w i o ∧
      expense i + Preorder.postElection (2^i) + 2*2^i ≤ 28*D+3 ∧
      2*2^i ≤ 4*D ∧
      (∀ v, CheckedStartup.count P ids (flood P ids (2^i) v) (2^i)
        (fun u => decide (u ∈ S)) v = S.card) ∧
      Usually n c (fun z : Draws n m (c+1) × Schedule36.Coins n S.card (c+1) =>
        Schedule36.correct G P (fun j => order (edge j)) S (2*2^i) z.1 z.2) := by
  obtain ⟨i,o,he,hr,⟨pos,poly,short⟩,hs⟩ := public_bounds hp hc hd hn hD hi hw hw'
  exact ⟨i,o,he,hr,short,hs S,joint h hp hn S c _ he.bound pos poly⟩

end AuditChecks
