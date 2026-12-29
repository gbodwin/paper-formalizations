import GraphRegularity.Short

noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Learn
variable {V : Type} [Fintype V]

def Prob (p : V → ℝ) := (∀ i, 0 ≤ p i) ∧ mass p = 1
def ev (p a : V → ℝ) := ∑ i, p i * a i
def unif (V : Type) [Fintype V] (_ : V) : ℝ := 1 / Fintype.card V
def normed (x : V → ℝ) (i : V) := x i / mass x

theorem unif_prob [Nonempty V] : Prob (unif V) := by
  have h : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  refine ⟨fun i => by unfold unif; positivity,?_⟩
  simp [mass,unif,h.ne']

theorem norm_prob {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hm : 0 < mass x) :
    Prob (normed x) := by
  refine ⟨fun i => div_nonneg (hx i) hm.le,?_⟩
  unfold normed
  change (∑ i, x i / mass x) = 1
  rw [← sum_div]
  exact div_self hm.ne'

def play (x : V → ℝ) := if 0 < mass x then normed x else unif V
def update (x a : V → ℝ) (i : V) := max 0 (x i + (a i - (⌈ev (play x) a⌉₊:ℝ)))
def energy (x : V → ℝ) := ∑ i, (x i)^2

theorem play_prob [Nonempty V] {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Prob (play x) := by
  unfold play
  split
  · exact norm_prob hx ‹_›
  · exact unif_prob

theorem center {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (a : V → ℝ) :
    (∑ i, x i * (a i - ev (play x) a)) = 0 := by
  by_cases h : 0 < mass x
  · have eq : ev (play x) a = (∑ i, x i * a i) / mass x := by
      rw [play,ite_eq_left h,ev]
      simp_rw [normed,div_mul_eq_mul_div,← sum_div]
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul]
    rw [eq,show ∑ i, x i = mass x from rfl,mul_div_cancel₀ _ h.ne',sub_self]
  · have e : ∀ i, x i = 0 := by
      intro i
      exact le_antisymm ((single_le_sum (fun j _ => hx j) (mem_univ i)).trans (le_of_not_gt h)) (hx i)
    simp [e]

theorem range_ev {p a : V → ℝ} (hp : Prob p) {W : ℝ}
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ W) : 0 ≤ ev p a ∧ ev p a ≤ W := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hp.1 _) (ha i).1,?_⟩
  apply le_trans (b := ∑ i, p i * W)
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i).2 (hp.1 _)
  rw [← sum_mul,show ∑ i, p i = 1 from hp.2,one_mul]

theorem energy_step [Nonempty V] {x a : V → ℝ} (hx : ∀ i, 0 ≤ x i) {W : ℝ}
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ W-1) :
    energy (update x a) ≤ energy x + Fintype.card V * W^2 := by
  apply le_trans (b := ∑ i, (x i ^ 2 + 2 * (x i * (a i - (⌈ev (play x) a⌉₊:ℝ))) + W^2))
  · apply sum_le_sum
    intro i _
    obtain ⟨l,u⟩ := range_ev (play_prob hx) ha
    obtain ⟨l',u'⟩ := ha i
    have c := Nat.le_ceil (ev (play x) a)
    have b := Nat.ceil_lt_add_one l
    have e : (a i - (⌈ev (play x) a⌉₊:ℝ))^2 ≤ W^2 :=
      sq_le_sq' (by linarith) (by linarith)
    unfold update
    rcases le_total 0 (x i + (a i - (⌈ev (play x) a⌉₊:ℝ))) with h|h
    · rw [max_eq_right h]
      linarith only [e]
    · rw [max_eq_left h]
      linarith only [e,sq_nonneg (x i + (a i - (⌈ev (play x) a⌉₊:ℝ)))]
  have k : (∑ i, x i * (a i - (⌈ev (play x) a⌉₊:ℝ))) ≤ 0 :=
    (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
       (sub_le_sub_left (Nat.le_ceil (ev (play x) a)) (a i)) (hx i))).trans_eq (center hx a)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,energy]
  linarith only [k]


theorem gain {p : V → ℝ} (hp : Prob p) (x a : V → ℝ) :
    ev p x + (ev p a - (⌈ev (play x) a⌉₊:ℝ)) ≤ ev p (update x a) := by
  apply le_trans (b := ∑ i, p i * (x i + (a i - (⌈ev (play x) a⌉₊:ℝ))))
  · simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,
      show ∑ i, p i = 1 from hp.2,one_mul,ev]
    exact le_rfl
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hp.1 _)

def run (reward : (V → ℝ) → V → ℝ) (t : ℕ) : V → ℝ :=
  Nat.rec (motive := fun _ => V → ℝ) 0 (fun _ x => update x (reward (play x))) t

theorem run_zero (reward : (V → ℝ) → V → ℝ) : run reward 0 = 0 := rfl

theorem run_step (reward : (V → ℝ) → V → ℝ) (t : ℕ) :
    run reward (t+1) = update (run reward t) (reward (play (run reward t))) := rfl

theorem run_nn (reward : (V → ℝ) → V → ℝ) (t : ℕ) (i : V) :
    0 ≤ run reward t i := by
  cases t with
  | zero => exact le_rfl
  | succ t => exact le_max_left _ _

theorem succeeds [Nonempty V] (reward : (V → ℝ) → V → ℝ) (pass : (V → ℝ) → Prop)
    {p : V → ℝ} (hp : Prob p) {W γ : ℝ} (hg : 0 < γ)
    (spec : ∀ z, Prob z → ¬pass z →
      (∀ i, 0 ≤ reward z i ∧ reward z i ≤ W-1) ∧ γ+1 ≤ ev p (reward z) - ev z (reward z))
    (T : ℕ) (ht : Fintype.card V * W^2 < T * γ^2) :
    ∃ t < T, pass (play (run reward t)) := by
  by_contra! bad
  have ih (t : ℕ) (le : t ≤ T) :
      energy (run reward t) ≤ t * (Fintype.card V * W^2) ∧
      t * γ ≤ ev p (run reward t) := by
    induction t with
    | zero => simp [energy,ev,run_zero]
    | succ t ih =>
      have h := ih (by omega)
      have hx := run_nn reward t
      have q := spec _ (play_prob hx) (bad t le)
      have g := gain hp (run reward t) (reward (play (run reward t)))
      have ceil := Nat.ceil_lt_add_one (range_ev (play_prob hx) q.1).1
      rw [run_step,Nat.cast_succ]
      exact ⟨by linarith only [h.1,energy_step hx q.1],by linarith only [h.2,q.2,g,ceil]⟩
  obtain ⟨h,k⟩ := ih T le_rfl
  have pos : (0:ℝ) < T := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) ht) (sq_nonneg γ)
  have s : ev p (run reward T) ≤ Real.sqrt (energy (run reward T)) := by
    refine (range_ev hp (a := run reward T) (fun i => ⟨run_nn _ _ _,?_⟩)).2
    exact (Real.le_sqrt_of_sq_le (single_le_sum (f := fun j => run reward T j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)))
  have u := pow_le_pow_left₀ (mul_nonneg pos.le hg.le) (k.trans s) 2
  rw [Real.sq_sqrt (show 0 ≤ energy (run reward T) from sum_nonneg (fun _ _ => sq_nonneg _))] at u
  linarith only [u,h,mul_lt_mul_of_pos_left ht pos]
end GraphRegularity.Learn
