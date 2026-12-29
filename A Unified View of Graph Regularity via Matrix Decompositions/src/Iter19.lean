import Transfer19
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Uniform

structure State (V : Type) where
  J : Type
  finite : Fintype J
  exists_label : Nonempty J
  f : V → J

attribute [instance] State.finite State.exists_label

variable {V : Type} [Fintype V] [Nonempty V]
variable (G : Graph V) (α : ℝ) (find : Mat V → Cut V)

def start (V : Type) : State V := ⟨Unit,inferInstance,inferInstance,fun _ => ()⟩
def err (P : State V) := G.adj - coarse G.adj (observed G.adj α) P.f
def ask (P : State V) := findAll (err G α P) P.f find
def amount (P : State V) := tests (err G α P) (cells P.f (ask G α find P))

def tag (P : State V) (i : V) : P.J × (P.J × P.J → Bool × Bool) :=
  (P.f i,fun b => ((ask G α find P b).1 i,(ask G α find P b).2 i))

def advance (P : State V) : State V :=
  ⟨Set.range (tag G α find P),inferInstance,inferInstance,Set.rangeFactorization _⟩

def iterate (t : ℕ) : State V :=
  Nat.rec (motive := fun _ => State V) (start V) (fun _ P => advance G α find P) t

theorem step (t : ℕ) : iterate G α find (t+1) = advance G α find (iterate G α find t) := rfl

theorem sameTag (P : State V) (i j : V)
    (e : (advance G α find P).f i = (advance G α find P).f j) :
    tag G α find P i = tag G α find P j := congrArg Subtype.val e

theorem refines (P : State V) : Split (advance G α find P).f P.f :=
  fun i j h => congrArg Prod.fst (sameTag G α find P i j h)

theorem count (t : ℕ) : Fintype.card (iterate G α find t).J ≤ Fintype.card V := by
  cases t with
  | zero => exact (show Fintype.card Unit ≤ Fintype.card V by rw [Fintype.card_unit]; exact Fintype.card_pos)
  | succ t =>
    rw [step]
    exact Fintype.card_le_of_surjective (Set.rangeFactorization (tag G α find (iterate G α find t))) Set.rangeFactorization_surjective

theorem jump {q h : ℕ} (hq : q ≤ tw h) : q * 4^(q*q) ≤ tw (h+5) := by
  let m := tw h
  have hp : 1 ≤ m := tw_mono.monotone (Nat.zero_le h)
  have ht : 4*m ≤ tw (h+2) := by
    have h1 := tw_double h
    have h2 := tw_double (h+1)
    change 2*tw (h+1) ≤ tw (h+2) at h2
    unfold m
    omega
  have e : q + 2*(q*q) ≤ tw (h+4) := by
    have v : q ≤ 2^m := hq.trans Nat.lt_two_pow_self.le
    have u : 2^m ≤ 2^m * 2^m := Nat.le_mul_of_pos_right _ (by positivity)
    apply le_trans (b := 2^(4*m))
    · rw [show 4*m = 2 + (m+m) + (2*m-2) by omega,pow_add]
      apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
      rw [pow_add,pow_add]
      have v' := Nat.mul_le_mul v v
      norm_num
      omega
    · rw [tw]
      exact Nat.pow_le_pow_right (by decide) (ht.trans (tw_mono.monotone (by omega)))
  rw [tw]
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) e)
  rw [pow_add,pow_mul 2 2 (q*q)]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le le_rfl

theorem width (t : ℕ) : Fintype.card (iterate G α find t).J ≤ tw (5*t) := by
  induction t with
  | zero => exact (show Fintype.card Unit ≤ tw 0 by simp [tw])
  | succ t ih =>
    rw [step,show 5*(t+1) = 5*t+5 by omega]
    apply le_trans _ (jump ih)
    let P := iterate G α find t
    have e : Fintype.card (advance G α find P).J ≤
        Fintype.card (P.J × (P.J × P.J → Bool × Bool)) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    simpa [Fintype.card_prod,Fintype.card_fun] using e

theorem seen (P : State V) {d : V → ℝ} (hd : ∀ i, 0 < d i) (ha : 0 < α)
    (he : ∀ i, 0 < observed G.adj α i)
    {δ : ℝ} {Y : Mat V} (near : ∀ D, |rect (G.adj - Y) D| ≤ δ) :
    amount G α find P ≤ 3 * (2*(Fintype.card P.J:ℝ)^2 * δ +
      mass d * ‖proj Y d (advance G α find P).f - proj Y d P.f‖) + 2 * Fintype.card V * α := by
  apply transfer_bound G hd ha he (refines G α find P) (D := ask G α find P)
  · exact fun b i j h => congrArg Prod.fst (congrFun (congrArg Prod.snd (sameTag G α find P i j h)) b)
  · exact fun b i j h => congrArg Prod.snd (congrFun (congrArg Prod.snd (sameTag G α find P i j h)) b)
  · exact fun _ hc hm => progress G.adj Y hd _ hc hm near

end GraphRegularity.Uniform
