import Generate.Work
noncomputable section
namespace PolynomialVFT.Generate
open SimpleGraph Finset Propagation
attribute [local instance] Classical.propDecidable

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {q : ℕ} [NeZero q]
variable {rank : V ≃ Fin (Fintype.card V)} {g : Plan} {h : I → V → ZMod q}
variable {e : I ≃ Fin g.keys} {W k f D B : ℕ} {G : SimpleGraph V} {w : Sym2 V → ℝ}

def factor (D W : ℕ) :=
  1104*W + 18*16*(200*D+40)*(1+2*(160*D^2*(10*(2+2*D)))*20^2)

/-- The old graph invoice with no abstract preparation allowance, plus the new
trial, arithmetic, loop and output count. -/
def total (G : SimpleGraph V) (w : Sym2 V → ℝ) (k D : ℕ) (g : Plan) (h : I → V → ZMod q) :=
  preparation g (Fintype.card V) +
    (incremental V).invoice (bucketSets h) G w k (10*(2+2*D)) 0

def Certified (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (rank : V ≃ Fin (Fintype.card V)) (k f D W B : ℕ) (g : Plan) :=
  ∃ (I : Type) (_ : Fintype I) (q : ℕ) (_ : NeZero q) (h : I → V → ZMod q)
    (e : I ≃ Fin g.keys),
    Matches g rank h e ∧ Ready g f W ∧ g.keys ≤ B ∧
    package G w k f D B h ∧
    Result G ((incremental V).oracle.result (bucketSets h) G w k (10*(2+2*D))) w k f
      (2*(160*D^2*(10*(2+2*D)))*20^2) ∧
    ∀ U : ℕ, f^(k-1)*Fintype.card V^(k+1) ≤ U^k →
      f * total G w k D g h ≤ factor D W * B *
        target (Fintype.card V) G.edgeFinset.card k f U

theorem absorb {n m U : ℕ} (hf : 1 ≤ f) (hd : f*n ≤ m)
    (hp : preparation g n ≤ 1104*W*B*f*n) :
    f*preparation g n ≤ 1104*W*B*target n m k f U := by
  have hn : n ≤ m := (Nat.le_mul_of_pos_left _ hf).trans hd
  have h : f^2*n ≤ target n m k f U := by
    unfold target
    rw [mul_comm (f^2)]
    exact (Nat.mul_le_mul_right _ hn).trans (Nat.le_add_left _ _)
  apply (Nat.mul_le_mul_left _ hp).trans
  convert Nat.mul_le_mul_left (1104*W*B) h using 1
  ring

theorem certified [Nonempty I] (hk : 1 ≤ k) (hf : 1 ≤ f) (hw : 1 ≤ W)
    (hd : Dense G f) (hp : package G w k f D B h)
    (u : Matches g rank h e) (a : Ready g f W) :
    Certified G w rank k f D W B g := by
  have he := Fintype.card_congr e
  rw [Fintype.card_fin] at he
  have hb := he ▸ hp.1
  have hh : 1 ≤ g.keys := he ▸ Fintype.card_pos (α:=I)
  have hz := prep_bound hf hw hd.1 hh hb a u
  have ho := (incremental V).refinement (bucketSets h) G w k (10*(2+2*D)) 0 hk
  refine ⟨I,_,q,_,h,e,u,a,hb,hp,?_,?_⟩
  · rw [ho.1]
    exact hp.2.1.2.2.2
  · intro U hu
    have ht := (deterministic_cost G w hk hp hu).2
    have hm := absorb (k:=k) (U:=U) hf hd.2 hz
    unfold total
    rw [mul_add]
    apply (Nat.add_le_add hm (le_trans (Nat.mul_le_mul_left f ?_) ht)).trans
    · unfold factor
      exact le_of_eq (by ring)
    · unfold Incremental.invoice
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (Nat.zero_le _) _)) _

end PolynomialVFT.Generate
