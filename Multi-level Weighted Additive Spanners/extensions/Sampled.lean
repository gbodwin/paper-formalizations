import Prepare
namespace MLWAS.Continuous.Original
open Finset Pack
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : MLWAS.Graph V} {n p c : ℕ}

theorem parameters (pc : 0 < c) (bd : p ≤ c^4) :
    let a := n / c^3
    n ≤ (2*c^2)*(max 1 a*c) ∧ p*(6*a) ≤ 6*n*c := by
  let a := n / c^3
  constructor
  · have u : n < (a+1)*c^3 := by rw [mul_comm]; exact Nat.lt_mul_div_succ n (by positivity)
    have l : a+1 ≤ 2*max 1 a := by omega
    apply u.le.trans
    apply (Nat.mul_le_mul_right _ l).trans
    change 2 * max 1 a * c^3 ≤ (2*c^2)*(max 1 a*c)
    exact le_of_eq (by ring)
  · have b : a*c^3 ≤ n := Nat.div_mul_le_self _ _
    calc
      _ ≤ c^4 * (6*a) := Nat.mul_le_mul_right _ bd
      _ = 6 * (a*c^3) * c := by ring
      _ ≤ _ := by gcongr

theorem prem (G : MLWAS.Graph V) : Coin.Premise G 64 := by
  intro P hp
  let n := Fintype.card V
  let c := ⌈root4 P.card⌉₊
  let a := n / c^3
  obtain ⟨hc,pc,sz⟩ := fourth (card_pos.mpr hp)
  change 0 < c at hc
  change P.card ≤ c^4 at pc
  change (c:ℝ) ≤ 2*root4 P.card at sz
  obtain ⟨rate,bd⟩ := parameters (n:=n) hc pc
  obtain ⟨H,sub,_,cost,ok⟩ := scan (G:=G) (seed_sub (lift G) c) (seed_light (lift G) c)
    hc rate P
  have h : H.card ≤ 7*n*c := by
    have b : (Pack.seed (lift G) c).card ≤ n*c := seed_card .. 
    apply cost.trans
    exact (Nat.add_le_add b bd).trans (by ring_nf; exact le_rfl)
  refine ⟨H,sub,?_,_,by positivity,?_,ok⟩
  · have h' : (H.card:ℝ) ≤ 7*n*c := by exact_mod_cast h
    apply h'.trans
    apply (mul_le_mul_of_nonneg_left sz (by positivity)).trans
    change 7*(n:ℝ)*(2*root4 P.card) ≤ 64*n*root4 P.card
    have : 0 ≤ (n:ℝ)*root4 P.card := by unfold root4; positivity
    linarith
  · push_cast
    have b := pow_le_pow_left₀ (Nat.cast_nonneg c) sz 2
    rw [mul_pow,root4,Real.sq_sqrt (by positivity)] at b
    linarith

theorem preparation (G : MLWAS.Graph V) : AhmedEtAlPreparation G 64 :=
  Coin.prepare (by norm_num) (prem G)

theorem sampled (hw : 1 ≤ G.W) (P : Finset (V × V)) :
    ∃ F, Rounds G 64 P F ∧ F ⊆ G.E ∧ (∀ e ∈ P, MLWAS.Covers G F (6*G.W) e.1 e.2) ∧
      (F.card:ℝ) ≤ 3200*Fintype.card V*G.W*root4 P.card := by
  simpa only [show (50:ℝ)*64 = 3200 by norm_num] using
    Coin.sampled_pairwise (by norm_num) (prem G) hw P

end
end MLWAS.Continuous.Original
