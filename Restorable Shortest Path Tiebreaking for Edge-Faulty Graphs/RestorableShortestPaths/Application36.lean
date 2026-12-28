import RestorableShortestPaths.Schedule36
import RestorableShortestPaths.Startup
import RestorableShortestPaths.CoreWindowProbability

/-! Public bounds and two independent sources of randomness in Lemma 36.
Startup is the tree-count test archived with 3fa92a0. -/
namespace RestorableShortestPaths.Distributed.Schedule36
open Schedule Parameters Discovery Local Truncated
variable {n m c D w : Nat} {G : Graph (Fin n)} {P : Neighbors n}
  {edge : Fin m → Arc (Fin n)} {ids : Fin n → Nat}

theorem public_bounds (hp : Input G P) (hc : Connected G) (hd : Diameter G D)
    (hn : 2 ≤ n) (hD : D ≤ n) (hi : Function.Injective ids) (hw : ∀ x, ids x < 2^w)
    (hw' : 0 < w) :
    ∃ i o, Elected G P ids D w i o ∧
      expense i + Preorder.postElection (2^i) + 2*2^i ≤ 28*D+3 ∧
      (0 < 2*2^i ∧ 2*2^i ≤ n^3 ∧ 2*2^i ≤ 4*D) ∧
      ∀ (S : Finset (Fin n)) v, CheckedStartup.count P ids (flood P ids (2^i) v) (2^i)
        (fun u => decide (u ∈ S)) v = S.card := by
  obtain ⟨i,o,he,ht,hcount,_⟩ := CheckedStartup.startup hp hc hd hn hi hw hw'
  have hr := he.size
  have h4 : 4*n ≤ n^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (by nlinarith : 4 ≤ n^2)
  refine ⟨i,o,he,ht,⟨by positivity,by omega,by omega⟩,hcount⟩

abbrev Coins (n σ r : Nat) :=
  Private.Draw n (degree n 3 r) (rawWidth n n 3 r σ) r

def correct [NeZero n] (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (S : Finset (Fin n)) (d : Nat) (a : Draws n m c) (x : Coins n S.card c) : Prop :=
  let A := fun v => (P v).toFinset
  let B := jobs (Local.setup P (distribute edge a)) (distanceSize n c) (fun y => decide (y ∈ S))
  let k := degree n 3 c
  let T := Setup.physical (m := n) A x d
  let out := fun v s => BlackBox.localState B A
    (Wire.run B A T d (3*k) (T s v d)) s v d s
  (∀ s v, Parameters.setup n 3 c d+3*k*(T s v d) ≤ slots n 3 c d S.card) ∧
    (selected out).card ≤ S.card*n ∧ Preserver G (graphOf (selected out)) S S 1

set_option maxHeartbeats 650000 in
theorem joint [NeZero n] (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (S : Finset (Fin n)) (c d : Nat) (hd : Diameter G d)
    (hpos : 0 < d) (hpoly : d ≤ n^3) :
    let sorted := fun i => order (edge i)
    Usually n c (fun z : Draws n m (c+1) × Coins n S.card (c+1) =>
      correct G P sorted S d z.1 z.2) := by
  classical
  intro sorted
  obtain ⟨hs,ho⟩ := order_presentation h
  have hw : Usually n (c+1) (fun a : Draws n m (c+1) => Good G sorted a) := by
    unfold Usually
    simpa only [Draws,Sample,Fintype.card_fun,Fintype.card_fin] using
      failure_count hs hn (edge_cap h) (c+1)
  apply Usually.conditional (Q := correct G P sorted S d) hn hw
  intro a ha
  have hA : ∀ v u, u ∈ (P v).toFinset ↔ G.adj v u := fun v u => by simp [hp v u]
  obtain ⟨bad,hb,_,_,ok⟩ := preserver hs ho hp (A := fun v => (P v).toFinset)
    hA hn S a ha hd hpos hpoly
  apply le_trans _ hb
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro x hx
  exact Classical.byContradiction fun hh => (Finset.mem_filter.mp hx).2 (ok x hh)

#print axioms public_bounds
#print axioms joint
end RestorableShortestPaths.Distributed.Schedule36
