import Amplification.Transfer
import Amplification.Statement
open SimpleGraph Finset
namespace Amplification.Threshold
open scoped Classical
noncomputable section
variable {k D : ℕ} {V : Type} [Fintype V] {G : SimpleGraph V} {hk : 0 < k}
  {H : SimpleGraph (V × Arm k D)}

lemma multiply (h : LongSpans (graph G hk D) H D (2*k-1)) {m : ℕ}
    (P : Finset (V × V))
    (lb : ∀ L, Spans G L P (2*k-1) → m ≤ L.edgeFinset.card) :
    D*m ≤ H.edgeFinset.card := by
  have ex (d : Fin D) : Nonempty (Fin m ↪ (restrict H hk d).edgeFinset) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin,Fintype.card_coe]
      exact lb _ (transfer h d P))
  let f (d) := Classical.choice (ex d)
  let key (q : Fin D × Fin m) := Sym2.map (point hk q.1) (f q.1 q.2).val
  have good (d : Fin D) (e : Sym2 V) (he : e ∈ (restrict H hk d).edgeSet) :
      Sym2.map (point hk d) e ∈ H.edgeSet := by
    induction e using Sym2.inductionOn with
    | _ x y => exact he
  have inj : Function.Injective key := by
    rintro ⟨d,i⟩ ⟨d',i'⟩ he
    have deq (a b : Sym2 V)
        (h : Sym2.map (point hk d) a = Sym2.map (point hk d') b) : d = d' := by
      induction a using Sym2.inductionOn with
      | _ a b' =>
        induction b using Sym2.inductionOn with
        | _ x y =>
          rw [Sym2.map_mk,Sym2.map_mk,Sym2.eq_iff] at h
          rcases h with h|h <;> exact congrArg Prod.fst
            (Sum.inl.inj (congrArg Prod.snd h.1))
    have hd : d = d' := deq _ _ he
    subst d'
    have hi : i = i' := (f d).injective (Subtype.ext
      (Sym2.map.injective (show Function.Injective (point hk d) from
        fun _ _ e => congrArg Prod.fst e) he))
    subst i'
    rfl
  have hc : (univ : Finset (Fin D × Fin m)).card ≤ H.edgeFinset.card :=
    card_le_card_of_injOn key (fun q _ => mem_edgeFinset.mpr
      (good q.1 _ (mem_edgeFinset.mp (f q.1 q.2).property))) inj.injOn
  simpa using hc

def factor (k : ℕ) := 36*(k+k*k)*10^k
def constant (k : ℕ) := factor k * (k+2) + factor k

/-- A family with size comparable to D times t^k and cost D times t^(k+1).
The terminal count claimed for the cited construction is not used. -/
theorem family (hk : 0 < k) (hd : 0 < D) (t : ℕ) (ht : 0 < t) :
    ∃ (W : Type) (_inst : Fintype W) (F : SimpleGraph W),
      D*t^k ≤ Fintype.card W ∧ Fintype.card W ≤ constant k*(D*t^k) ∧
      F.edgeFinset.card ≤ constant k*(D*t^(k+1)) ∧
      ∀ H, LongSpans F H D (2*k-1) → D*t^(k+1) ≤ H.edgeFinset.card := by
  let T : Finset (Clique.Side t) := univ
  let B := Product.graph (Clique.base t) T k
  let A := Product.Node T k
  have tsize : T.card = t*2 := by simp [T,Clique.Side]
  have t₁ : t ≤ T.card := by omega
  have t₂ : T.card ≤ 10*t := by omega
  have lo : t^k ≤ Fintype.card A := by
    refine le_trans ?_ (Product.nodes_lower ⟨0,hk⟩)
    rw [power hk t,mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left t₁ _) (t₁.trans (card_le_univ _))
  have hi : Fintype.card A ≤ factor k*t^k := by
    apply Product.node_bound.trans
    rw [power hk t]
    exact growth hk (by simp [Clique.Side];omega) (by omega) t₂
  have edges : B.edgeFinset.card ≤ factor k*t^(k+1) := by
    apply (Product.edges_upper _ _ _).trans
    have e : (Clique.base t).edgeFinset.card ≤ 36*t^2 := by
      apply card_edgeFinset_le_card_choose_two.trans
      rw [Nat.choose_two_right]
      simp only [Clique.Side,Fintype.card_prod,Fintype.card_fin]
      have := Nat.mul_le_mul_left (t*2) (Nat.sub_le (t*2) 1)
      apply (Nat.div_le_self _ _).trans; nlinarith
    have hd' : t^(k+1) = t^2*t^(k-1) := by rw [← pow_add]; congr 1; omega
    rw [hd']
    exact growth hk e (by nlinarith) t₂
  have arms : Fintype.card (Arm k D) = D*k+(D+1) := by simp [Arm]
  have n : Fintype.card (A × Arm k D) ≤ factor k*(k+2)*(D*t^k) := by
    rw [Fintype.card_prod,arms]
    apply (Nat.mul_le_mul hi (show D*k+(D+1) ≤ D*(k+2) by nlinarith)).trans
    exact le_of_eq (by ring)
  refine ⟨A × Arm k D,inferInstance,graph B hk D,?_,?_,?_,?_⟩
  · rw [Fintype.card_prod,arms,mul_comm D]
    exact Nat.mul_le_mul lo (by omega)
  · exact n.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  · apply (edge_bound B hk D).trans
    apply (Nat.add_le_add (Nat.mul_le_mul_left D edges)
      (n.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left D
        (Nat.pow_le_pow_right ht (Nat.le_succ k)))))).trans
    exact le_of_eq (by unfold constant; rw [pow_succ]; ring)
  · intro H hH
    exact multiply hH _ (Clique.lower t hk)

end
end Amplification.Threshold
