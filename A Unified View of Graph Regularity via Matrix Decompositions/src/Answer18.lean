import Search18
import GraphRegularity.Unconditional

noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Learn
open Oracle GraphRegularity.Dynamic
variable {V : Type} [Fintype V] [Nonempty V]

def length (K ε : ℝ) (s : ℕ) := 1 + ⌈18 * (4*K+1) * s / ε⌉₊
def slack (K ε m : ℝ) := ε*m/(4*K+1)
def answer (A : Mat V) (K ε m : ℝ) (find : Mat V → Cut V) (s : ℕ)
    (ok : ℕ → Prop) (maximise : Bool) :=
  let τ := slack K ε m
  let r := length K ε s
  Dynamic.solve A (learned A τ find r) τ find (tree V) r ok maximise

theorem calibration {s : ℕ} {B K ε m : ℝ} (hk : 0 ≤ K) (he : 0 < ε) (hm : 0 < m)
    (hb : 0 ≤ B) (hen : 2 * B * (4*K+1) ≤ Real.sqrt s * (ε*m)) :
    let τ := slack K ε m
    let L := 4*(4*K+1)/ε
    0 < τ ∧ 0 < L ∧ 2*m / L ≤ τ/2 ∧ B ≤ Real.sqrt s * (τ/2) ∧
    18 * L * B^2 ≤ length K ε s * τ^2 := by
  intro τ L
  have ht : 0 < τ := by unfold τ slack; positivity
  have hl : 0 < L := by unfold L; positivity
  have h : B ≤ Real.sqrt s * (τ/2) := by
    unfold τ slack
    field_simp
    linarith only [hen]
  refine ⟨ht,hl,?_,h,?_⟩
  · unfold τ slack L
    field_simp
    linarith
  · have q := pow_le_pow_left₀ hb h 2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at q
    have k : 18 * L * (s:ℝ) / 4 ≤ length K ε s := by
      unfold L length
      push_cast
      apply le_trans (b := 18 * (4*K+1) * s / ε)
      · apply le_of_eq
        ring
      · linarith only [Nat.le_ceil (18 * (4*K+1) * s / ε)]
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ 18*L by positivity),
      mul_le_mul_of_nonneg_right k (sq_nonneg τ)]

theorem corollary6 (A : Mat V) (find : Mat V → Cut V) {s : ℕ} {B K ε m : ℝ}
    (ha : ∀ p, 0 ≤ A p) (ht : total A = 2*m) (hm : 0 < m)
    (hs : 0 < s) (promise : ∃ d, Pseudo A d s B)
    (he : 0 < ε) (hen : 2 * B * (4*K+1) ≤ Real.sqrt s * (ε*m))
    (hk : 0 ≤ K) (oracle : Guarantee find K)
    (ok : ℕ → Prop) (maximise : Bool) :
    let T := answer A K ε m find s ok maximise
    ∀ S, ok S.card → ok T.card ∧
      signed maximise (Dynamic.score A S) ≤ signed maximise (Dynamic.score A T) + ε*m := by
  obtain ⟨d,hp⟩ := promise
  have hb : 0 ≤ B := (mul_nonneg (mass_nn hp.1) (norm_nonneg _)).trans hp.2
  let τ := slack K ε m
  let r := length K ε s
  obtain ⟨hτ,hl,budget,enough,room⟩ := calibration hk he hm hb hen
  rw [← ht] at budget
  have hr : 0 < r := by unfold r length; omega
  have ht' : 0 < total A := by rw [ht]; positivity
  let D := learned A τ find r
  obtain ⟨hd,_,close⟩ := learned_prop A τ find r ha ht' hτ hr hs hp enough hl budget room hk oracle
  have hd' : 0 < mass D := positive_mass hd
  let t := tree V
  let C := fun i : Fin r => chosen A D τ find i.val
  let c := fun i : Fin r => coeff A D τ find i.val
  have bound (i : Fin r) : |c i| * (part D C univ (i,true) * part D C univ (i,false)) ≤ τ := by
    apply le_trans _ (term_bound A D τ find hd' hτ i.val)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [sq]
    exact mul_le_mul (part_bound hd C univ _).2 (part_bound hd C univ _).2
      (part_bound hd C univ _).1 hd'.le
  have prec : 2 * r * (height t : ℝ) * τ ≤ resolution r (height t) * τ := by
    unfold resolution
    push_cast
    change 0 < τ at hτ
    linarith only [hτ]
  have tree_ok := (balanced (V := V)).choose_spec
  intro T S hS
  have ans := optimize A hd t tree_ok.2.1 tree_ok.1 C c _ (short A D τ find hd r)
    (by unfold resolution; omega) prec bound close ok maximise S hS
  have e : 2 * (K * (2 * τ)) + τ = ε*m := by
    unfold τ slack
    field_simp
    ring
  change _ ∧ _ ≤ _ + (2 * (K * (2 * τ)) + τ) at ans
  rwa [e] at ans

theorem exact_search (A : Mat V) {s : ℕ} {B ε m : ℝ}
    (ha : ∀ p, 0 ≤ A p) (ht : total A = 2*m) (hm : 0 < m)
    (hs : 0 < s) (promise : ∃ d, Pseudo A d s B)
    (he : 0 < ε) (hen : 10 * B ≤ Real.sqrt s * (ε*m))
    (ok : ℕ → Prop) (maximise : Bool) :
    let T := answer A 1 ε m enumerate s ok maximise
    ∀ S, ok S.card → ok T.card ∧
      signed maximise (Dynamic.score A S) ≤ signed maximise (Dynamic.score A T) + ε*m :=
  corollary6 A enumerate ha ht hm hs promise he (by linarith only [hen])
    zero_le_one exact_ordinary ok maximise

end GraphRegularity.Learn
