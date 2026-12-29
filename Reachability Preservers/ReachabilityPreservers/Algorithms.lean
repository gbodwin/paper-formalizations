import ReachabilityPreservers.Condensation
import ReachabilityPreservers.Steiner
import Mathlib.Data.Nat.Log

namespace ReachabilityPreservers
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

def bits (n : ℕ) := Nat.log 2 n + 1

theorem high_probability (n c : ℕ) : n^2*n^c ≤ 2^((c+2)*bits n) := by
  rw [mul_comm (c+2),pow_mul,mul_comm (n^2),← pow_add]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _

/-- A finite scan-count formulation with an explicit threshold and failure exponent. -/
def Fast (G P : Graph V) (S : Finset V) (R B c : ℕ) : Prop :=
  ∃ r : V → V, Representatives G r ∧
    let D := dag G r
    let Q := rename r P
    let T := S.image r
    let t := scans T
    let k := (c+2)*bits (Fintype.card V)
    Ranked D (fun v => (ancestors G v).card) ∧
    (∃ A b j, Run Q R k t D A b j) ∧
    (∀ A b j, Run Q R k t D A b j →
      (∃ H, Expansion G r A H ∧ Preserves G H P ∧ H.card ≤ B) ∧
      (b = false → j ≤ 6*k*G.card*S.card)) ∧
    0 < mass k D.card ∧
    Fintype.card V ^ c * failures Q R k D.card t D ≤ mass k D.card

theorem fast_of_bound (G P : Graph V) (S : Finset V) (src : ∀ p ∈ P, p.1 ∈ S)
    (R B c : ℕ) (hn : 0 < Fintype.card V)
    (upper : RP V P.card S.card ≤ R) (size : 2*Fintype.card V + 2*R ≤ B) :
    Fast G P S R B c := by
  let n := Fintype.card V
  let k := (c+2)*bits n
  obtain ⟨r,h,rank,run,a,pos,b⟩ := condensed_run G P S src R k upper
  refine ⟨r,h,rank,run,fun A flag j v => ?_,pos,?_⟩
  · obtain ⟨⟨H,f,p,u⟩,w⟩ := a A flag j v
    exact ⟨⟨H,f,p,u.trans size⟩,w⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by exact Nat.pow_pos hn)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (high_probability n c)).trans b

theorem theorem_three_scans (G P : Graph V) (S : Finset V) (src : ∀ p ∈ P, p.1 ∈ S)
    (hn : 0 < Fintype.card V) (c : ℕ) :
    let n := Fintype.card V
    let a := Nat.sqrt (n * (P.card*S.card))
    Fast G P S (3*n+a) (8*n+2*a) c := by
  exact fast_of_bound G P S src _ _ c hn (rp_one _ _) (by omega)

theorem theorem_nine_scans (G P : Graph V) (S : Finset V) (src : ∀ p ∈ P, p.1 ∈ S)
    (hn : 2 ≤ Fintype.card V) (hp : 1 ≤ P.card) (c : ℕ) :
    let R := RP V P.card S.card
    Fast G P S R (6*R) c :=
  fast_of_bound G P S src _ _ c (by omega) le_rfl (rp_linear P S src hn hp)

theorem threshold (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, 0 < k ∧ n^4 ≤ k^7 ∧ k^7 ≤ 128*n^4 := by
  obtain ⟨a,h,g⟩ := Directions.bracket 1 7 (n^4) (by decide) (by decide)
  rw [one_mul] at h g
  have t : 0 < a := by
    by_contra! e
    have z : a = 0 := by omega
    rw [z] at g
    have : 0 < n^4 := by positivity
    omega
  refine ⟨a+1,by omega,g.le,?_⟩
  calc
    _ ≤ (2*a)^7 := Nat.pow_le_pow_left (by omega) _
    _ = 128*a^7 := by rw [mul_pow]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem theorem_four_finite (G P : Graph V) (hn : 0 < Fintype.card V) :
    let n := Fintype.card V
    ∃ k : ℕ, 0 < k ∧ n^4 ≤ k^7 ∧ k^7 ≤ 128*n^4 ∧
      ∃ J, Preserves G J (thick G P k) ∧
      ∀ H A B C, SteinerOptimal G P H → ThinOK G P A k → A.card ≤ C*k*H.card →
        (H.card^7 < n^5 → Preserves G B P ∧ B.card ≤ C*k*H.card) →
        Preserves G (better G P B (A ∪ J)) P ∧
        (better G P B (A ∪ J)).card ≤ (C+6+8*bits n)*k*H.card := by
  obtain ⟨k,pos,lo,hi⟩ := threshold _ hn
  have small : P.card < 2^(2*bits (Fintype.card V)) := by
    have b := card_le_univ P
    rw [Fintype.card_prod,← sq] at b
    rw [mul_comm,pow_mul]
    exact b.trans_lt (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
      (by decide))
  refine ⟨k,pos,lo,hi,?_⟩
  simpa only [← mul_assoc,show 4*2 = (8:ℕ) from rfl] using
    theorem_eleven_finite G P k _ pos hn lo small

theorem terminal_counterexample :
    ∃ E P H : Graph (Fin 2), SteinerOptimal E P H ∧
      H.card < ((P.image Prod.fst) ∪ (P.image Prod.snd)).card := by
  let e : Fin 2 × Fin 2 := (0,1)
  let E : Graph (Fin 2) := {e}
  refine ⟨E,E,E,⟨⟨by rfl,fun _ _ => id⟩,fun J h => ?_⟩,by decide +revert⟩
  have u := h.2 e (mem_singleton_self _) (.single (mem_singleton_self _))
  rcases u.cases_head with t|⟨x,f,_⟩
  · exact ((by decide : e.1 ≠ e.2) t).elim
  rw [show E.card = 1 from card_singleton _]
  exact card_pos.mpr ⟨_,f⟩

omit [DecidableEq V] [Fintype V] in
theorem singleton_subset {G : Graph V} (x : V) :
    Preserves G ∅ (({x} : Finset V) ×ˢ ({x} : Finset V)) := by
  refine ⟨empty_subset _,fun p hp _ => ?_⟩
  obtain ⟨a,b⟩ := mem_product.mp hp
  rw [mem_singleton.mp a,mem_singleton.mp b]

end ReachabilityPreservers
