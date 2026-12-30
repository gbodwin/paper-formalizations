import Hierarchy.PromotionCost
import Hierarchy.UpperTheorem
set_option autoImplicit false
namespace Hierarchy.Upper.Promote
open scoped Classical
open Finset
noncomputable section
variable {V : Type} [Fintype V] {K R i : ℕ}

omit [Fintype V] in
theorem terminal (G : Graph V) (A : Finset V) (L : ℕ) :
    ∃ E : Edges V, E.card ≤ A.offDiag.card * L ∧ Join G (subgraph G E) A ∅ L 0 0 := by
  have choosePath (p : V × V) : ∃ E : Edges V, E.card ≤ L ∧
      ∀ n ≤ L, Near G p.1 p.2 n → Near (subgraph G E) p.1 p.2 n := by
    by_cases h : Near G p.1 p.2 L
    · obtain ⟨m,hm,w⟩ := h.min
      obtain ⟨E,e,g⟩ := path_set w.1
      exact ⟨E,e.trans hm,fun n _ hn => g.weaken (shortest_le w hn)⟩
    exact ⟨∅,by simp,fun _ l w => (h (w.weaken l)).elim⟩
  choose path cost fits using choosePath
  let E := A.offDiag.biUnion path
  refine ⟨E,by apply Finset.card_biUnion_le_card_mul; exact fun p _ => cost p,?_⟩
  intro u hu v hv m hm g
  left
  by_cases h : u = v
  · subst v; exact (Near.refl _ _).weaken (by omega)
  have t : (u,v) ∈ A.offDiag := mem_offDiag.mpr ⟨hu,hv,h⟩
  exact (fits (u,v) m hm g).lift (Upper.mono (Finset.subset_biUnion_of_mem path t))

def bill (G : Graph V) (K R : ℕ) (s : History V) :=
  (K+2)*Fintype.card V + 5 * price G K R 1 s + ∑ i ∈ range (K+1), price G K R i s

def centers (s : History V) (K i : ℕ) : Set V := if i ≤ K then ↑(pool s i) else ∅

theorem assemble (G : Graph V) (s : History V) (hk : 2 ≤ K) (R : ℕ) :
    ∃ D : Edges V, D.card ≤ bill G K R s ∧ Nonempty (Layers G (subgraph G D) K R 1 2) := by
  let A := centers s K
  have empty : A (K+1) = ∅ := by simp [A,centers]
  obtain ⟨E,hE,base⟩ := first G (A 1)
  obtain ⟨D,hD,cD,jD⟩ := purchase base (A 2) ((R+2*1+2*1)^1)
  choose f cf hf using fun i => forest G (A i)
  let L (i : ℕ) := if 2 ≤ i then (R+2*1+2*1)^i else 0
  have buy (i : ℕ) : ∃ P : Edges V,
      P.card ≤ (if 2 ≤ i then price G K R i s else 0) ∧
      Join G (subgraph G P) (A i) (A (i+1)) (L i) 0 0 := by
    by_cases hi : 2 ≤ i
    · by_cases h : i = K
      · subst i
        rw [empty, show A K = (pool s K : Set V) by simp [A,centers]]
        simpa [price,factor,L,hi,show ¬ K ≤ 1 by omega,Nat.mul_comm] using terminal G (pool s K) (L K)
      obtain ⟨P,b,w⟩ := join_exact G (A i) (A (i+1)) (L i)
      refine ⟨P,b.trans ?_,w⟩
      by_cases t : i < K
      · simp [A,centers,t.le,show i+1 ≤ K by omega,price,h,factor,L,hi,show ¬i ≤ 1 by omega,Nat.mul_comm]
      have z : pairs G (A i) (A (i+1)) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro q hq
        have g := (member hq).1
        simp [A,centers,show ¬i ≤ K by omega] at g
      simp [z]
    obtain ⟨P,b,w⟩ := join_exact G (A i) (A (i+1)) (L i)
    exact ⟨P,by simpa [hi,L] using b,w⟩
  choose p cp hp using buy
  let F := (Finset.range (K+1)).biUnion (fun i => f (i+1))
  let P := (Finset.range (K+1)).biUnion p
  let out := D ∪ F ∪ P
  have bF : F.card ≤ (K+1)*Fintype.card V := by
    rw [← Finset.card_range (K+1)]
    apply Finset.card_biUnion_le_card_mul
    exact fun _ _ => cf _
  have bP : P.card + price G K R 0 s + price G K R 1 s ≤
      ∑ i ∈ range (K+1), price G K R i s := by
    let a i := if 2 ≤ i then price G K R i s else 0
    have t : P.card ≤ ∑ i ∈ range (K+1), a i :=
      card_biUnion_le.trans (sum_le_sum fun i _ => cp i)
    have step (k : ℕ) (h : 1 ≤ k) :
        (∑ i ∈ range (k+1), a i) + price G K R 0 s + price G K R 1 s =
          ∑ i ∈ range (k+1), price G K R i s := by
      induction k,h using Nat.le_induction with
      | base => simp [sum_range_succ,a]
      | succ k h ih =>
        rw [sum_range_succ,sum_range_succ (fun i => price G K R i s),
          show a (k+1) = price G K R (k+1) s by simp [a,show 2 ≤ k+1 by omega]]
        omega
    exact (Nat.add_le_add_right (Nat.add_le_add_right t _) _).trans (step K (by omega)).le
  have b0 : price G K R 0 s = (pairs G Set.univ (A 1)).card := by
    simp [price,factor,pool,A,centers,show 1 ≤ K by omega,show 0 ≠ K by omega]
  have b1 : price G K R 1 s = (pairs G (A 1) (A 2)).card := by
    simp [price,factor,A,centers,show 1 ≤ K by omega,hk,show 1 ≠ K by omega]
  have kd : D ⊆ out := Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨out,?_,⟨⟨A,fun _ _ e => e.1,baseMono base (hD.trans kd),?_,?_,empty⟩⟩⟩
  · have o : out.card ≤ D.card + F.card + P.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    unfold bill
    simp only [Nat.add_mul,Nat.one_mul] at bF ⊢
    omega
  · intro i hi hn
    apply (hf i).enlarge
    cases i with
    | zero => omega
    | succ i =>
      have inc : f (i+1) ⊆ F := Finset.subset_biUnion_of_mem (fun j => f (j+1))
        (Finset.mem_range.mpr (show i < K+1 by omega))
      exact inc.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  · intro i hi hn
    by_cases he : i = 1
    · subst i; exact jD.enlarge kd
    have inc : p i ⊆ P := Finset.subset_biUnion_of_mem _ (Finset.mem_range.mpr (by omega))
    simpa [extra,margin,L,he,show 2 ≤ i by omega] using
      (hp i).enlarge (D := out) (inc.trans Finset.subset_union_right)

end
end Hierarchy.Upper.Promote
