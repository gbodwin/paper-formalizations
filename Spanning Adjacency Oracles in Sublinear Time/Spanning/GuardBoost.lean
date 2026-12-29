import Spanning.GuardProduct

/-! Turn the uniform bound on every replicated empirical distribution
into a single randomized reader good on every member of a finite family.
This finite proof uses integer weights and the elementary binomial bound. -/
namespace Spanning.Lower.Guard
open Finset Exposure
variable {A R : Type}

noncomputable def mistakes (P : A → R → Prop) (x : A) (rs : List R) :=
  (rs.map fun r => errorBit (P x r)).sum

noncomputable def potential (U : Finset A) (P : A → R → Prop) (rs : List R) :=
  ∑ x ∈ U, 2^(mistakes P x rs)

theorem weight_step (U : Finset A) (P : A → R → Prop) (rs : List R) (r : R) :
    potential U P (r::rs) = potential U P rs +
      ∑ x ∈ U, 2^(mistakes P x rs)*errorBit (P x r) := by
  unfold potential
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have h : mistakes P x (r::rs) = mistakes P x rs + errorBit (P x r) := by
    simp [mistakes,add_comm]
  rw [h,pow_add]
  unfold errorBit
  split <;> simp
  omega

theorem sequence (U : Finset A) (P : A → R → Prop)
    (step : ∀ w : A → ℕ, (∀ x, 0 < w x) →
      ∃ r, 4*(∑ x ∈ U, w x*errorBit (P x r)) ≤ ∑ x ∈ U, w x) (t : ℕ) :
    ∃ rs : List R, rs.length = t ∧ 4^t * potential U P rs ≤ 5^t*U.card := by
  induction t with
  | zero => exact ⟨[],rfl,by simp [potential,mistakes]⟩
  | succ t ih =>
    obtain ⟨rs,len,b⟩ := ih
    obtain ⟨r,e⟩ := step (fun x => 2^(mistakes P x rs)) (fun _ => Nat.two_pow_pos _)
    have h : 4*potential U P (r::rs) ≤ 5*potential U P rs := by
      rw [weight_step]
      unfold potential
      omega
    refine ⟨r::rs,by simp [len],?_⟩
    rw [pow_succ,pow_succ]
    linarith only [Nat.mul_le_mul_left (4^t) h,b]

theorem empirical (U : Finset A) (P : A → R → Prop) (live : U.Nonempty)
    (step : ∀ w : A → ℕ, (∀ x, 0 < w x) →
      ∃ r, 4*(∑ x ∈ U, w x*errorBit (P x r)) ≤ ∑ x ∈ U, w x) :
    ∃ rs : List R, 0 < rs.length ∧ ∀ x ∈ U, 3*mistakes P x rs ≤ rs.length := by
  let m := 125*U.card
  have mp : 0 < m := Nat.mul_pos (by decide) (card_pos.mpr live)
  have cap : 125^m*U.card ≤ 128^m := by
    have h := bernoulli_nat 125 3 m
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 125)
    apply le_trans _ h
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by unfold m;omega)
  obtain ⟨rs,len,e⟩ := sequence U P step (3*m)
  refine ⟨rs,by rw [len];omega,?_⟩
  intro x hx
  have h : 2^(mistakes P x rs) ≤ 2^m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^(3*m) by positivity)
    apply le_trans (Nat.mul_le_mul_left _ (show 2^(mistakes P x rs) ≤ potential U P rs from
      single_le_sum (f := fun x => 2^(mistakes P x rs)) (fun _ _ => Nat.zero_le _) hx))
    apply e.trans
    rw [pow_mul 5 3 m,pow_mul 4 3 m,← mul_pow]
    exact cap
  have le : mistakes P x rs ≤ m :=
    le_of_not_gt (fun a => h.not_gt (Nat.pow_lt_pow_right (by decide) a))
  omega

variable {n b N p q k d a : ℕ}

def lcaGood (d a : ℕ) (I : Input n) (Q : ReaderTree n q) : Prop :=
  let H := projected (port n d) I (answers (port n d) I Q)
  Spans I.graph H ∧ a*H.card ≤ 2*(n*d)

/-- One uniform finite list of deterministic local answer procedures.
A single element of the list is chosen for all edge queries. The same
list works pointwise on every member of U. -/
theorem uniform_reader (L : Fin b × Vertex n ≃ Vertex N)
    (U : Finset (Input n)) (live : U.Nonempty)
    (regular : ∀ I ∈ U, ∀ v, I.degree v = d)
    (bp : 0 < b) (np : 0 < n) (dp : 0 < d) (ap : 0 < a)
    (P : Scheme N p q)
    (ok : ∀ x ∈ boards U b, 2*P.coins.card ≤ 3*(wins P (copies L x) k false).card)
    (budget : 32*(p*(n*d)+a*5*(2*k+p*(n*d))) ≤ b*(n*d)) :
    ∃ rs : List (ReaderTree n (probes q a)), 0 < rs.length ∧
      ∀ I ∈ U, 3*mistakes (lcaGood d a) I rs ≤ rs.length := by
  classical
  apply empirical U _ live
  intro w wp
  let B := U.sigma fun I => range (w I)
  have non : B.Nonempty := by
    obtain ⟨I,h⟩ := live
    exact ⟨⟨I,0⟩,mem_sigma.mpr ⟨h,mem_range.mpr (wp I)⟩⟩
  have law (x : Fin b → (Σ _ : Input n, ℕ)) (hx : x ∈ boards B b) :
      Sigma.fst ∘ x ∈ boards U b :=
    Fintype.mem_piFinset.mpr fun j => (mem_sigma.mp (Fintype.mem_piFinset.mp hx j)).1
  obtain ⟨Q,e⟩ := product_reader L B Sigma.fst non
    (fun z hz => regular z.1 (mem_sigma.mp hz).1) bp np dp ap P
    (fun x hx => ok _ (law x hx)) budget
  refine ⟨Q,?_⟩
  simpa only [B,sum_sigma,sum_const,nsmul_eq_mul,Nat.cast_id,card_sigma,card_range,
    lcaGood] using e

end Spanning.Lower.Guard
