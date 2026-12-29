import Bids
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable
variable {d : Rows n m} {r : ℚ}
open Raw Raw.Binary CorrectedRuntime

theorem fresh {X : Type} [Fintype X] (p : Law X) (l : ℕ)
    (old : (Fin l → X) → Prop) (new : (Fin (l+1) → X) → Prop)
    (fail : (Fin l → X) → X → Prop) (δ : ℝ)
    (step : ∀ x y, old x → ¬ fail x y → new (Fin.cons y x))
    (bound : ∀ x, p.prob (fail x) ≤ δ) :
    (productLaw p).prob (fun z => ¬ new z) ≤
      (productLaw p).prob (fun x => ¬ old x) + δ := by
  let u := Fin.consEquiv (n:=l) (fun _ => X)
  have he : (productLaw p).prob (fun z => ¬new z) =
      ∑ x : Fin l → X, (productLaw p).mass x * p.prob (fun y => ¬new (Fin.cons y x)) := by
    unfold Law.prob productLaw
    dsimp only
    rw [← Equiv.sum_comp u,Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    rw [Fin.prod_univ_succ]
    simp only [u,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,mul_ite,mul_zero]
    rw [mul_comm]
  rw [he]
  calc
    _ ≤ ∑ x : Fin l → X, (productLaw p).mass x*((if ¬ old x then 1 else 0)+δ) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ ((productLaw p).nonneg x)
      apply le_trans (p.prob_mono (Q:=fun y => ¬old x ∨ fail x y)
        (fun y h => by by_contra! hn;exact h (step x y hn.1 hn.2)))
      apply le_trans (p.prob_or_le (fun _ => ¬old x) (fail x))
      rw [Law.prob_const]
      by_cases ho : old x <;> simpa [ho] using bound x
    _ = _ := by
      simp_rw [mul_add,mul_ite,mul_one,mul_zero]
      rw [sum_add_distrib,← sum_mul,(productLaw (J:=Fin l) p).total,one_mul]
      unfold Law.prob
      congr 1
      apply sum_congr rfl
      intro x _
      by_cases h : old x <;> simp [h]

def execute (d : Rows n m) (r : ℚ) (b f a : ℕ) (T : Fin (q+1) → Ids m) :
    (l : List (Fin m)) → Tape m q a l.length → List (Fin m) :=
  List.rec (motive := fun l => Tape m q a l.length → List (Fin m))
    (fun _ => []) (fun e _ prev x =>
      choose d r b f T e (prev fun i => x i.succ) (x 0))

theorem exec_cons (x : Tape m q a es.length) (y : Batch m q a) :
    execute d r b f a T (e::es) (Fin.cons y x) =
      choose d r b f T e (execute d r b f a T es x) y := by
  simp [execute]

theorem adaptive (hd : Represents d G w A b) (hr : Fits b r) (ht : (r:ℝ) = (t:ℝ))
    (hb : Cover G A H q T) (hf : 2*f ≤ q) (ha : 0 < a) (ht' : 1 ≤ t)
    (hs : ∀ j ∈ es, j ∈ A ∧ j ∉ H) :
    (productLaw (batch m q a f)).prob (fun x =>
      ¬ History G w t f H T es (execute d r b f a T es x)) ≤
      (es.length:ℝ)*(((q+1:ℕ):ℝ)*(2*Real.exp (-(a:ℝ)/128))) := by
  induction es with
  | nil =>
    have h : ∀ x : Tape m q a 0, History G w t f H T [] (execute d r b f a T [] x) :=
      fun _ => .nil
    simp [h,Law.prob]
  | cons e l ih =>
    have hs' := fun j hj => hs j (List.mem_cons_of_mem e hj)
    have he := hs e List.mem_cons_self
    let ok := fun (l : List (Fin m)) (x : Tape m q a l.length) =>
      History G w t f H T l (execute d r b f a T l x)
    have h := fresh (batch m q a f) l.length (ok l) (ok (e::l))
      (fun x => bad G w t f T e (execute d r b f a T l x).toFinset)
      (((q+1:ℕ):ℝ)*(2*Real.exp (-(a:ℝ)/128))) (by
        intro x y hx hy
        unfold ok
        rw [exec_cons]
        exact choose_spec hd hr ht hb hf ha ht' he.1 he.2 (fun j hj => (hs' j hj).1) hx y hy)
      (fun _ => batch_bound _ ha)
    apply h.trans
    rw [List.length_cons,Nat.cast_add l.length 1,Nat.cast_one,add_mul (l.length:ℝ),one_mul]
    exact add_le_add (ih hs') le_rfl

end LightEFTSpanners.NativeWeighted.Layers.Sampler
