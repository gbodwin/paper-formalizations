import RestorableShortestPaths.CoreSetup

/-!
# Lemma 36 and Theorem 8(1)

The parameterized local program is independent of the edge enumeration
used for the probability proof. It takes one round for private edge words,
then at most D+σ further rounds until both endpoints know the output. The
program need not be told D or σ. The bound holds simultaneously for all
source sets and all edge failures. The local ranking proof supplies the
schedule directly without a shared seed or a scheduling black box.
-/

namespace RestorableShortestPaths.Distributed.Local

open Binary Randomized

variable {n m c D : Nat} {G : Graph (Fin n)} {edge : Fin m → Arc (Fin n)}
    {P : Neighbors n}

theorem edge_cap (h : Presentation G (List.ofFn edge)) : 2*m ≤ n*(n-1) := by
  classical
  let H : SimpleGraph (Fin n) := ⟨G.adj,⟨fun _ _ h => G.symm h⟩,⟨fun _ => G.loopless⟩⟩
  have he : Presentation (Graph.ofSimpleGraph H) (List.ofFn edge) := h
  have hb := H.card_edgeFinset_le_card_choose_two
  rw [← he.size,List.length_ofFn,Fintype.card_fin,Nat.choose_two_right] at hb
  omega

/-- Every setup or data transmission respects this fixed-size allowance.
An empty optional packet costs no bits. -/
def Bandwidth (n c : Nat) : Prop :=
  (∀ (x y : Fin n) (mine : Fin n → Sample n c) (bs : Bits),
    send x y mine = some bs → bs.length ≤ (27+2*c)*n.log2) ∧
  (∀ (r : Row n) (y : Fin n) (k : Nat) (bs : Bits),
    stamped (distanceSize n c) k r y = some bs → bs.length ≤ (27+2*c)*n.log2)

theorem bandwidth (hn : 2 ≤ n) (c : Nat) : Bandwidth n c := by
  have hl : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hn)
  have hb := small hn c
  rw [Nat.add_mul] at hb
  constructor
  · intro x y mine bs he
    rw [setup_length he,Nat.add_mul]
    unfold distanceSize baseSize at hb
    omega
  · intro r y k bs he
    have := stamp_length he
    rw [Nat.add_mul]
    omega

def Outcome (G : Graph (Fin n)) (P : Neighbors n) (D : Nat) (t : Tape n c) : Prop :=
  let net := setup P t
  let b := distanceSize n c
  ∀ S : Finset (Fin n),
    (∀ (x : Fin n) K, (sentSlots net b S x K).card ≤ S.card) ∧
    ∀ k, D + S.card ≤ k →
      let R := live net b S k
      let A := selected R
      A.card ≤ S.card*n ∧ Preserver G (graphOf A) S S 1 ∧
      (∀ x y, (graphOf A).adj x y ↔ x ≠ y ∧
        (heard net b S y x k = true ∨ y ∈ parents (R x))) ∧
      (∀ x, broadcast b k (R x) = none)

theorem outcome (h : Presentation G (List.ofFn edge)) (ho : Increasing edge)
    (hp : Input G P) (hd : Diameter G D) (a : Draws n m c) (ha : Good G edge a) :
    Outcome G P D (distribute edge a) := by
  obtain ⟨ρ,hρ⟩ := ATW.generate ha
  obtain ⟨hr,_,hc,hrest⟩ := theorem19 ha hρ
  have hg : Generated G (weight edge a) (ρ []) := hρ [] (by simp [Valid]) (by simp)
  have hin := incoming h ho hp a
  have hf : Fits G (weight edge a) (ρ []) (distanceSize n c) := fits a (edge_cap h) hg
  dsimp only [Outcome]
  intro S
  refine ⟨per_port hg hin hf S,?_⟩
  intro k hk
  obtain ⟨hcount,hpres⟩ := live_preserver hg hin hf hd hr hc hrest S
    (show D+S.card-1 ≤ k by omega)
  refine ⟨hcount,hpres,fun x y => both_endpoints hg hin hf hd S x y hk,?_⟩
  intro x
  rw [broadcast,live_eq,quiescent hg hin hf hd S hk]
  rfl

/-- Complete one-fault distributed guarantee, in the private-word product
space. The addresses Fin n fix the common identifier range. Each draw is
used by just one lower endpoint, as checked in private_only. -/
theorem lemma36 (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hd : Diameter G D) (c : Nat) :
    Bandwidth n c ∧
    let sorted := fun i => order (edge i)
    let bad := fun a : Draws n m c => ¬ Outcome G P D (distribute sorted a)
    ∀ [DecidablePred bad], (Finset.univ.filter bad).card * n^c ≤ (2^drawSize n c)^m := by
  refine ⟨bandwidth hn c,?_⟩
  intro sorted bad _
  classical
  obtain ⟨hs,ho⟩ := order_presentation h
  apply le_trans _ (failure_count hs hn (edge_cap h) c)
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
  exact fun hg => ha (outcome hs ho hp hd a hg)

theorem lemma36_bits (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hd : Diameter G D) (c : Nat) :
    let sorted := fun i => order (edge i)
    let bad := fun coin : Fin m → Fin (drawSize n c) → Bool =>
      ¬ Outcome G P D (distribute (c := c) sorted (fun i => sampleIndex (coin i)))
    ∀ [DecidablePred bad], (Finset.univ.filter bad).card * n^c ≤ (2^drawSize n c)^m := by
  intro sorted bad _
  classical
  rw [bad_tapes_eq (fun a : Draws n m c => ¬ Outcome G P D (distribute sorted a))]
  exact (lemma36 h hp hn hd c).2

end RestorableShortestPaths.Distributed.Local
