import Rounds19
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Uniform
variable {V J : Type} [Fintype V] [Fintype J]

def volume (w : V → ℕ) (f : V → J) (a : J) :=
  ∑ i, if f i = a then w i else 0

def denom (w : V → ℕ) (f : V → J) (b : J × J) :=
  volume w f b.1 * volume w f b.2

def mult (w : V → ℕ) (f : V → J) := ∏ b, denom w f b

theorem mult_bound (w : V → ℕ) (hw : ∀ i, 0 < w i) (f : V → J)
    (hf : Function.Surjective f) :
    0 < mult w f ∧ mult w f ≤ ((∑ i, w i)^2)^(Fintype.card V ^ 2) := by
  have h (a) : 0 < volume w f a := by
    obtain ⟨i,hi⟩ := hf a
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_univ _,by simp [hi,hw]⟩
  have u (a) : volume w f a ≤ ∑ i, w i := by
    apply sum_le_sum
    intro i _
    split <;> simp
  refine ⟨prod_pos fun b _ => Nat.mul_pos (h b.1) (h b.2),?_⟩
  by_cases e : Nonempty V
  · have p : 0 < ∑ i, w i := sum_pos (fun i _ => hw i) univ_nonempty
    apply le_trans (b := ∏ _ : J × J, (∑ i, w i)^2)
    · apply prod_le_prod
      intro b _
      rw [sq]
      exact Nat.mul_le_mul (u _) (u _)
    rw [prod_const,card_univ,Fintype.card_prod,← sq]
    exact Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left (Fintype.card_le_of_surjective _ hf) _)
  · have : IsEmpty V := not_nonempty_iff.mp e
    have : IsEmpty J := ⟨fun j => by obtain ⟨i,_⟩ := hf j; exact isEmptyElim i⟩
    simp [mult]

def table (Z : V × V → ℕ) (w : V → ℕ) (f : V → J) (p : V × V) : ℤ :=
  let b := block f p
  let other := ∏ c ∈ univ.erase b, denom w f c
  (mult w f:ℤ) * Z p -
    (other:ℤ) * w p.1 * w p.2 * (∑ q ∈ cell f b, Z q : ℕ)

theorem exact_table (A : Mat V) (e : V → ℝ) (f : V → J)
    {Z : V × V → ℕ} {w : V → ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hz : ∀ p, A p = Z p / t) (hw : ∀ i, e i = w i / u) (hp : ∀ i, 0 < w i)
    (p : V × V) :
    (table Z w f p : ℝ) = (mult w f * t) * (A - coarse A e f) p := by
  have he (i) : 0 < e i := by rw [hw]; exact div_pos (by exact_mod_cast hp i) hu
  have hs (a) : side e f (fun _ => true) a = volume w f a / u := by
    simp [volume,side,hw,sum_div,ite_div]
  let b := block f p
  let other := ∏ c ∈ univ.erase b, denom w f c
  have eq : mult w f = denom w f b * other := (mul_prod_erase _ _ (mem_univ b)).symm
  have hd : 0 < denom w f b := by
    apply Nat.mul_pos
    · exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨p.1,mem_univ _,by simp [b,block,hp]⟩
    · exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨p.2,mem_univ _,by simp [b,block,hp]⟩
  have weig : weight e f b = (denom w f b:ℝ)/u^2 := by
    rw [weight_factor f he,hs,hs,denom,Nat.cast_mul,div_mul_div_comm,sq]
  have m : (∑ q ∈ cell f b, A q) = (∑ q ∈ cell f b, Z q : ℕ) / t := by
    simp [hz,sum_div]
  change (((mult w f:ℤ) * Z p - (other:ℤ) * w p.1 * w p.2 * (∑ q ∈ cell f b, Z q : ℕ) : ℤ) : ℝ)
     = _ * (A p - e p.1 * e p.2 * density A e f b)
  rw [density,weig,m,hz,hw,hw,eq]
  push_cast
  have hpos : 0 < (denom w f b:ℝ) := by exact_mod_cast hd
  field_simp

theorem rescale (A R : Mat V) {c K : ℝ} (hc : 0 < c) (h : ∀ p, R p = c * A p)
    (find : Mat V → Cut V) (oracle : Oracle.Guarantee find K) (C : Cut V) :
    |rect A C| ≤ K * |rect A (find R)| := by
  have eq (D) : |rect R D| = c * |rect A D| := by
    have v : rect R D = c * rect A D := by
      simp only [rect,mul_sum,h,mul_ite,mul_zero]
    rw [v,abs_mul,abs_of_pos hc]
  have e := oracle R C
  rw [eq,eq,mul_left_comm K] at e
  exact le_of_mul_le_mul_left e hc

def volumes (Z : V × V → ℕ) (a b : ℕ) (i : V) := b * (∑ j, Z (i,j)) + a

theorem rational_weights (Z : V × V → ℕ) {a b t : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (A : Mat V) (hz : ∀ p, A p = Z p / (t:ℝ)) :
    (∀ i, 0 < volumes Z a b i) ∧
    (∀ i, observed A (a / ((b:ℝ)*t)) i = (volumes Z a b i:ℝ) / ((b:ℝ)*t)) ∧
    (∑ i, volumes Z a b i) = b * (∑ p, Z p) + Fintype.card V * a := by
  refine ⟨fun i => Nat.add_pos_right _ ha,fun i => ?_,?_⟩
  · simp only [observed,degree,hz,← sum_div,volumes]
    push_cast
    field_simp
  · simp [volumes,sum_add_distrib,← mul_sum,Fintype.sum_prod_type]

variable [Nonempty V]
theorem realized (G : Graph V) (α : ℝ) (find : Mat V → Cut V) (i : ℕ) :
    Function.Surjective (iterate G α find i).f ∧ Function.Surjective (walk G α find i).f := by
  cases i with
  | zero =>
    obtain ⟨v⟩ := ‹Nonempty V›
    have h : Function.Surjective (start V).f := by
      intro y
      exact ⟨v,by change () = (y : Unit); cases y; rfl⟩
    exact ⟨h,h⟩
  | succ i =>
    rw [step,next]
    exact ⟨Set.rangeFactorization_surjective,Set.rangeFactorization_surjective⟩

end GraphRegularity.Uniform
