import WeakMargin19
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Uniform
variable {V J L : Type} [Fintype V] [Fintype J] [Fintype L]

omit [Fintype L] in
theorem weak_transfer (G : Graph V) {α : ℝ} (ha : 0 < α) (he : ∀ i, 0 < observed G.adj α i)
    {d : V → ℝ} (hd : ∀ i, 0 < d i) {f : V → J} {g : V → L} (hf : Split g f)
    {C : Cut V} (hs : Reads g C.1) (ht : Reads g C.2)
    {B : ℝ} (h : ∀ D, Sees g D → |rect (G.adj-coarse G.adj d f) D| ≤ B) :
    |rect (G.adj - coarse G.adj (observed G.adj α) f) C| ≤ 5*B + 2 * Fintype.card V * α := by
  let A := G.adj
  let e := observed A α
  let r := fun S i => drift f e d (f i) S
  have hd1 : ∑ p : V × V, A p * r C.1 p.1 ≤ Fintype.card V * α + 2*B := by
    rw [Fintype.sum_prod_type]
    simp_rw [← sum_mul]
    exact drift_one _ ha he hd hf hs h
  have hd2 : ∑ p : V × V, A p * r C.2 p.2 ≤ Fintype.card V * α + 2*B := by
    rw [Fintype.sum_prod_type,sum_comm]
    have sym (i j) : A (i,j) = A (j,i) := G.adj_symm (j,i)
    apply le_trans _ (drift_one _ ha he hd hf ht h)
    apply sum_le_sum
    intro i _
    rw [degree,sum_mul]
    apply sum_le_sum
    intro j _
    exact (congrArg (· * r C.2 i) (sym j i)).le
  have t : |rect (coarse A d f) C - rect (coarse A e f) C| ≤
      (Fintype.card V * α + 2*B)+(Fintype.card V * α + 2*B) := by
    rw [coarse,coarse,transfer A f hd,transfer A f he,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (add_le_add hd1 hd2)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    simpa only [sub_self,abs_zero,zero_add] using! product_error
      (G.adj_nonneg p) (a := frac d f C.1 (f p.1)) (y := frac e f C.2 (f p.2))
      (frac_bounds f he C.1 (f p.1)) (frac_bounds f hd C.2 (f p.2))
      (G.adj p * frac d f C.1 (f p.1) * frac d f C.2 (f p.2))
  have k := h C (by
    intro p q eq
    rw [inside,inside,hs _ _ (congrArg Prod.fst eq),ht _ _ (congrArg Prod.snd eq)])
  rw [rect_sub] at k ⊢
  exact (abs_sub_le _ (rect (coarse A d f) C) _).trans ((add_le_add k t).trans_eq (by ring))

variable [Nonempty V] (G : Graph V) (α : ℝ) (find : Mat V → Cut V)
def singleAsk (P : State V) := find (err G α P)
def singleAmount (P : State V) := |rect (err G α P) (singleAsk G α find P)|
def singleTag (P : State V) (i : V) : P.J × Bool × Bool :=
  (P.f i,(singleAsk G α find P).1 i,(singleAsk G α find P).2 i)

def grow (P : State V) : State V :=
  ⟨Set.range (singleTag G α find P),inferInstance,inferInstance,Set.rangeFactorization _⟩

def walk (t : ℕ) : State V :=
  Nat.rec (motive := fun _ => State V) (start V) (fun _ P => grow G α find P) t

theorem next (t : ℕ) : walk G α find (t+1) = grow G α find (walk G α find t) := rfl

theorem identical (P : State V) (i j : V)
    (e : (grow G α find P).f i = (grow G α find P).f j) :
    singleTag G α find P i = singleTag G α find P j := congrArg Subtype.val e

theorem ref (P : State V) : Split (grow G α find P).f P.f :=
  fun i j h => congrArg Prod.fst (identical G α find P i j h)

theorem parts (t : ℕ) : Fintype.card (walk G α find t).J ≤ 4^t := by
  induction t with
  | zero => exact (show Fintype.card Unit ≤ 4^0 by simp)
  | succ t ih =>
    rw [next,pow_succ]
    let P := walk G α find t
    have e : Fintype.card (grow G α find P).J ≤ Fintype.card (P.J × Bool × Bool) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    apply le_trans e
    simpa [Fintype.card_prod] using Nat.mul_le_mul_right 4 ih

theorem inspection (P : State V) {d : V → ℝ} (hd : ∀ i, 0 < d i) (ha : 0 < α)
    (he : ∀ i, 0 < observed G.adj α i)
    {δ : ℝ} {Y : Mat V} (near : ∀ D, |rect (G.adj - Y) D| ≤ δ) :
    singleAmount G α find P ≤ 5 * (2*δ +
      mass d * ‖proj Y d (grow G α find P).f - proj Y d P.f‖) + 2 * Fintype.card V * α := by
  apply weak_transfer G ha he hd (ref G α find P) (C := singleAsk G α find P)
  · exact fun i j h => congrArg Prod.fst (congrArg Prod.snd (identical G α find P i j h))
  · exact fun i j h => congrArg Prod.snd (congrArg Prod.snd (identical G α find P i j h))
  · exact fun _ hm => weak_progress G.adj Y hd _ _ hm near

end GraphRegularity.Uniform
