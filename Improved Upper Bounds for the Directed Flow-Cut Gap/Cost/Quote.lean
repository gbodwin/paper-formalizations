import Cost.Capacity
namespace Directed.Serial
open Finset Difference Maker Adaptive Ties
attribute [local instance] Difference.ordering
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {K : ℕ} {P : Finset (Pair V)} {U : Finset V} {w : Family V} {B : ℚ}

def machine (K : ℕ) (U : Finset V) (w : Family V) (B : ℚ) (j : Pair V) :=
  let t := load K (width (Fintype.card V)) (matrix G U j.1 j.2 B) (source G U w j)
  execute t (jobs V)

def quote (K : ℕ) (U : Finset V) (z : Report (Node V)) :=
  Potential.restore U fun i => (value (z.words (post i) (pre i)):ℚ)/K

def numeric (n : ℕ) := n*jobFee (2*n+1) (width n)
def probes (n : ℕ) := n*((2*n+1)^2+1)

theorem machine_spec (s : Ready G K P U w B) (hk : 0 < K) (kn : K ≤ Fintype.card V)
    (past : List (Finset V)) (log : Log V) (j : ↥P) :
    let n := Fintype.card V
    let z := machine G K U w B j.val
    quote K U z = propose (policy G) past log P U w B j.val ∧
      z.gates ≤ numeric n ∧ z.paths ≤ probes n ∧
      ∀ i, (z.words (post i) (pre i)).length = width n ∧
        (value (z.words (post i) (pre i)):ℚ) = Potential.price
          (plan G U j.val.1 j.val.2 B (w j.val)) i * K := by
  intro n z
  obtain ⟨f,h⟩ := seeded G s j
  have e := capacity G s kn j.val.1 j.val.2
  have m := load_spec e f (coeff G s.grid j.val.1 j.val.2) h
  obtain ⟨r,_,u,b⟩ := execute_spec hk m e f (jobs V)
  have link (i : V) : (z.words (post i) (pre i)).length = width n ∧
        (value (z.words (post i) (pre i)):ℚ) = Potential.price
          (plan G U j.val.1 j.val.2 B (w j.val)) i * K := by
    obtain ⟨l,t⟩ := r (post i) (pre i)
    simp only [slack,post,pre,Difference.matrix,eq_self,true_or,↓reduceIte,add_zero] at t
    exact ⟨l,t⟩
  refine ⟨?_,?_,?_,link⟩
  · unfold quote propose
    congr 1
    funext i
    rw [(link i).2,mul_div_cancel_right₀ _ (by positivity : (K:ℚ) ≠ 0)]
    rfl
  · simpa only [numeric,jobs,List.length_map,length_sort,card_univ,n,
      show Fintype.card (Node V) = 2*Fintype.card V+1 by simp [Node,two_mul]] using! u
  exact b.trans_le (work G U _ _ _ (Potential.extend G U j.val.1 (Maker.seed U (w j.val))))
end Directed.Serial
