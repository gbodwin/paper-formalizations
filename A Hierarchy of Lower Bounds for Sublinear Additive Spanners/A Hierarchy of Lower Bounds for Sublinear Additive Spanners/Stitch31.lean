import Balanced31
import Strict31
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
namespace Zero31
open scoped Classical
open Finset
noncomputable section
variable {V : Type} [Fintype V] {K R : ℕ}


def weight (U : ℕ → ℕ) (i : ℕ) := if i ≤ 1 then 1 else U i
def charge (G : Graph V) (K : ℕ) (U : ℕ → ℕ) (i : ℕ) (s : History V) : ℕ :=
  weight U i * (if i=K then (pool s i).offDiag.card else
    (pairs G (pool s i) (pool s (i+1))).card)

def invoice (G : Graph V) (K : ℕ) (U : ℕ → ℕ) (s : History V) :=
  (K+2)*Fintype.card V + 5 * charge G K U 1 s + ∑ i ∈ range (K+1), charge G K U i s

def supplement (G : Graph V) (A B : Finset V) :=
  Fintype.card V + (fringe G A B).card

/-- Different higher-level truncations can share one strict-ball purchase. -/
theorem stitch (G : Graph V) (s : History V) (hk : 2 ≤ K) (U : ℕ → ℕ) :
    let A := centers s K
    ∃ out : Edges V,
      out.card ≤ invoice G K U s + supplement G (pool s 1) (pool s 2) ∧
      Covers G (pool s 1) (pool s 2) out ∧
      Local G (subgraph G out) (A 1) 1 0 1 ∧
      (∀ i, 1 ≤ i → i ≤ K+1 → Forest G (subgraph G out) (A i)) ∧
      (∀ i, 1 ≤ i → i ≤ K → Join G (subgraph G out) (A i) (A (i+1))
        (U i) (extra 1 i) (margin 2 i)) := by
  intro A
  have empty : A (K+1) = ∅ := by simp [A,centers]
  obtain ⟨E,hE,base⟩ := first G (A 1)
  obtain ⟨Q,cQ,_,good⟩ := Zero31.buy G (pool s 1) (pool s 2)
  let D := E ∪ Q
  have cD : D.card ≤ E.card + Q.card := card_union_le _ _
  have hD : E ⊆ D := subset_union_left
  choose f cf hf using fun i => forest G (A i)
  let L (i : ℕ) := if 2 ≤ i then U i else 0
  have buy (i : ℕ) : ∃ P : Edges V,
      P.card ≤ (if 2 ≤ i then charge G K U i s else 0) ∧
      Join G (subgraph G P) (A i) (A (i+1)) (L i) 0 0 := by
    by_cases hi : 2 ≤ i
    · by_cases h : i = K
      · subst i
        rw [empty, show A K = (pool s K : Set V) by simp [A,centers]]
        simpa [charge,weight,L,hi,show ¬ K ≤ 1 by omega,Nat.mul_comm] using terminal G (pool s K) (L K)
      obtain ⟨P,b,w⟩ := join_exact G (A i) (A (i+1)) (L i)
      refine ⟨P,b.trans ?_,w⟩
      by_cases t : i < K
      · simp [A,centers,t.le,show i+1 ≤ K by omega,charge,h,weight,L,hi,show ¬i ≤ 1 by omega,Nat.mul_comm]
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
  have bP : P.card + charge G K U 0 s + charge G K U 1 s ≤
      ∑ i ∈ range (K+1), charge G K U i s := by
    let a i := if 2 ≤ i then charge G K U i s else 0
    have t : P.card ≤ ∑ i ∈ range (K+1), a i :=
      card_biUnion_le.trans (sum_le_sum fun i _ => cp i)
    have step (k : ℕ) (h : 1 ≤ k) :
        (∑ i ∈ range (k+1), a i) + charge G K U 0 s + charge G K U 1 s =
          ∑ i ∈ range (k+1), charge G K U i s := by
      induction k,h using Nat.le_induction with
      | base => simp [sum_range_succ,a]
      | succ k h ih =>
        rw [sum_range_succ,sum_range_succ (fun i => charge G K U i s),
          show a (k+1) = charge G K U (k+1) s by simp [a,show 2 ≤ k+1 by omega]]
        omega
    exact (Nat.add_le_add_right (Nat.add_le_add_right t _) _).trans (step K (by omega)).le
  have b0 : charge G K U 0 s = (pairs G Set.univ (A 1)).card := by
    simp [charge,weight,pool,A,centers,show 1 ≤ K by omega,show 0 ≠ K by omega]
  have b1 : charge G K U 1 s = (pairs G (A 1) (A 2)).card := by
    simp [charge,weight,A,centers,show 1 ≤ K by omega,hk,show 1 ≠ K by omega]
  have kd : D ⊆ out := Finset.subset_union_left.trans Finset.subset_union_left
  have one : A 1 = (pool s 1 : Set V) := by simp [A,centers,show 1 ≤ K by omega]
  have two : A 2 = (pool s 2 : Set V) := by simp [A,centers,hk]
  have strong : Covers G (pool s 1) (pool s 2) out := by
    intro x hx y hy n w d
    exact (good x hx y hy n w d).lift (Upper.mono (subset_union_right.trans kd))
  refine ⟨out,?_,strong,baseMono base (hD.trans kd),?_,?_⟩
  · have o : out.card ≤ D.card + F.card + P.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    rw [one,two] at b1
    unfold invoice supplement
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
    · subst i
      rw [one,two]
      intro x hx y hy n hn g
      rcases strong.join (U 1) x hx y hy n hn g with h|⟨u,v⟩
      · exact Or.inl h
      exact Or.inr ⟨u.more (by omega),v.more (by omega)⟩
    have inc : p i ⊆ P := Finset.subset_biUnion_of_mem _ (Finset.mem_range.mpr (by omega))
    simpa [extra,margin,L,he,show 2 ≤ i by omega] using
      (hp i).enlarge (D := out) (inc.trans Finset.subset_union_right)

end
end Zero31
