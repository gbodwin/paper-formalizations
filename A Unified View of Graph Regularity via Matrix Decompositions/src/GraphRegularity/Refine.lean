import GraphRegularity.Blocks
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Oracle
variable {V : Type} [Fintype V]

structure State (V : Type) [Fintype V] where
  n : ℕ
  f : V → Fin n
  z : Vec (V × V)

def State.ok (d : V → ℝ) (s : State V) :=
  ∀ p q, block s.f p = block s.f q → decode d s.z p = decode d s.z q

def Labels (n : ℕ) := Fin n × ((Fin n × Fin n) → Bool × Bool)

instance (n : ℕ) : Fintype (Labels n) := by unfold Labels; infer_instance

def width : ℕ → ℕ
  | 0 => 1
  | i+1 => Fintype.card (Labels (width i))

theorem labels_card (n : ℕ) : Fintype.card (Labels n) = n * 4^(n*n) := by
  unfold Labels
  simp [Fintype.card_prod]

theorem width_mono : Monotone width := by
  apply monotone_nat_of_le_succ
  intro i
  rw [width,labels_card]
  exact Nat.le_mul_of_pos_right _ (by positivity)

def start (V : Type) [Fintype V] : State V := ⟨1,fun _ => 0,0⟩

variable (A : Mat V) (d : V → ℝ) (τ : ℝ) (find : Mat V → Cut V)

def testsAt (s : State V) := queries find (A - raw d s.z) s.f

def signal (s : State V) := tests (A - raw d s.z) (testsAt A d find s)

def label (s : State V) (v : V) : Labels s.n :=
  (s.f v,fun b => ((testsAt A d find s b).1 v,(testsAt A d find s b).2 v))

def advance (s : State V) : State V :=
  ⟨Fintype.card (Labels s.n),fun v => Fintype.equivFin _ (label A d find s v),
    s.z + factor (mass d) τ (signal A d find s) •
      direction d (A - raw d s.z) (testsAt A d find s)⟩

def run : ℕ → State V
  | 0 => start V
  | i+1 => advance A d τ find (run i)

theorem run_width (i : ℕ) : (run A d τ find i).n = width i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,advance,width]
    dsimp only
    rw [ih]

theorem run_constant (hd : ∀ v, 0 < d v) (i : ℕ) :
    State.ok d (run A d τ find i) := by
  induction i with
  | zero =>
    intro p q _
    simp [run,start,decode]
  | succ i ih =>
    let s := run A d τ find i
    let C := testsAt A d find s
    let u := direction d (A - raw d s.z) C
    let a := factor (mass d) τ (signal A d find s)
    have hc : Within s.f C := legal _ _ _
    intro p q h
    change block (advance A d τ find s).f p = block (advance A d τ find s).f q at h
    have hp : label A d find s p.1 = label A d find s q.1 :=
      (Fintype.equivFin (Labels s.n)).injective (congrArg Prod.fst h)
    have hq : label A d find s p.2 = label A d find s q.2 :=
      (Fintype.equivFin (Labels s.n)).injective (congrArg Prod.snd h)
    have hb : block s.f p = block s.f q :=
      Prod.ext (congrArg (fun w : Labels s.n => w.1) hp) (congrArg (fun w : Labels s.n => w.1) hq)
    have hm (b) : inside (C b) p = inside (C b) q := by
      have h1 : (C b).1 p.1 = (C b).1 q.1 :=
        congrArg Prod.fst (congrFun (congrArg Prod.snd hp) b)
      have h2 : (C b).2 p.2 = (C b).2 q.2 :=
        congrArg Prod.snd (congrFun (congrArg Prod.snd hq) b)
      rw [inside,inside,h1,h2]
    have he (t : V × V) :
        decode d (s.z + a • u) t = decode d s.z t +
          if inside (C (block s.f t)) t then
            a * sign (rect (A - raw d s.z) (C (block s.f t))) else 0 := by
      change (s.z t + a * u t) / root d t = _
      unfold u
      rw [add_div,direction_entry hc]
      by_cases ht : inside (C (block s.f t)) t <;>
        simp [ht,atom,decode,← mul_assoc,(root_pos hd t).ne']
    change decode d (s.z + a • u) p = decode d (s.z + a • u) q
    rw [he,he,hb,hm]
    exact congrArg (· + _) (ih p q hb)

theorem run_drop {Y : Vec (V × V)}
    (hd : ∀ v, 0 < d v) (hm : 0 < mass d) (ht : 0 < τ) (i : ℕ)
    (near : tests (A - raw d Y) (testsAt A d find (run A d τ find i)) ≤ τ)
    (bad : 2 * τ < signal A d find (run A d τ find i)) :
    mass d ^ 2 * ‖Y - (run A d τ find (i+1)).z‖^2 + τ^2 <
    mass d ^ 2 * ‖Y - (run A d τ find i).z‖^2 := by
  let s := run A d τ find i
  let C := testsAt A d find s
  have hc : Within s.f C := legal _ _ _
  have hg := descent (Y - s.z) (direction d (A - raw d s.z) C) _ _
    (signal A d find s) hm ht (direction_norm hc hd _)
    ((discrepancy A Y s.z C).trans near) (bad.trans_le (le_abs_self _))
  rw [sub_sub] at hg
  exact hg

theorem find_good {Y : Vec (V × V)} {k : ℕ}
    (hd : ∀ v, 0 < d v) (hm : 0 < mass d) (ht : 0 < τ)
    (near : ∀ i < k, tests (A - raw d Y) (testsAt A d find (run A d τ find i)) ≤ τ)
    (bound : mass d * ‖Y‖ < Real.sqrt k * τ) :
    ∃ i < k, signal A d find (run A d τ find i) ≤ 2*τ := by
  by_contra! bad
  let E (j : ℕ) := mass d ^ 2 * ‖Y - (run A d τ find j).z‖^2
  have hb : (∑ _ ∈ range k, τ^2) ≤ ∑ i ∈ range k, (E i - E (i+1)) := by
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    exact le_sub_iff_add_le'.mpr (run_drop A d τ find hd hm ht i (near i h) (bad i h)).le
  rw [sum_const,card_range,nsmul_eq_mul,sum_range_sub'] at hb
  have hh : 0 ≤ E k := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hz : E 0 = mass d ^ 2 * ‖Y‖^2 := by simp [E,run,start]
  have ht' := (sq_lt_sq₀ (mul_nonneg hm.le (norm_nonneg _)) (by positivity)).mpr bound
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at ht'
  linarith only [hb,hh,hz,ht']

end GraphRegularity.Oracle
