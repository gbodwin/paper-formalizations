prelude
import MixedStage
namespace PairLaw
open JointCover LocalGraph Rounding Coins Sample Lottery
variable {n N P Q T : Nat}

def cells (P Q : Nat) := List.replicate P (true,false) ++ [(false,true)] ++
  List.replicate (Q-P-1) (false,false)

theorem partition (h : P < Q) :
    Marginal (cells P Q) Prod.fst 1 (toss P Q) ∧
    Marginal (cells P Q) Prod.snd 1 (coins Q) := by
  refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩⟩ <;> intro w <;>
    simp only [cells,append,rep,mcons,mnil,toss,coins,Nat.one_mul,Nat.add_zero]
  · rw [show Q-P = (Q-P-1)+1 by omega,Nat.add_mul,Nat.one_mul,Nat.add_sub_cancel];omega
  · rw [show Q-1=P+(Q-P-1) by omega,Nat.add_mul];omega

theorem ambig (h : P < Q) (x : E n) :
    count (draw (false,false) (cells P Q) (allPairs n)) (fun f => (f x).2 = true)*Q ≤
      (draw (false,false) (cells P Q) (allPairs n)).length := by
  have he := (partition h).2
  have ha := product he (allPairs n) (fun _ => 1)
  simp only [mconst,Nat.mul_one,Nat.one_pow,Nat.one_mul] at ha
  rw [ha,Sample.count,product he (allPairs n) (fun f => Sample.bit (f x = true)),
    Nat.one_pow,Nat.one_mul]
  have hz := Coins.heads (by omega : 0 < Q) (LocalGraph.pair x) (F := fun _ => 1) (fun _ _ _ => rfl)
  rw [mconst,Nat.mul_one] at hz
  apply Nat.le_trans _ (Nat.le_of_eq hz)
  apply Nat.mul_le_mul_right
  apply mono;intro f _
  cases hh : f x <;> simp

def Sure (P Q T : Nat) (f : E n → Seed) :=
  ∀ g : State n, (∀ x, (f x).2 = false → g x = (f x).1) →
    Success P Q T g

theorem outer (hp : 0 < P) (hq : P < Q) (hn : n ≤ N) (hN : 2 ≤ N)
    (hd : 36*Q*Sharp.floorDeg Sharp.K N ≤ n*P) (ht : n*Q^T ≤ (n*P)^T)
    (hf : n*n*N^5 ≤ Q) :
    Lottery.safe (draw (false,false) (cells P Q) (allPairs n)) (Sure P Q T) (N^4) := by
  let xs := draw (false,false) (cells P Q) (allPairs n)
  let ok := fun f : E n → Seed => Success P Q T (fun x => (f x).1)
  let border := fun f : E n → Seed => ∃ x, (f x).2 = true
  have hs : safe xs ok (N^5) := (project (partition hq).1 (by decide) _ _).mpr
    (lemma_B_1 hp (Nat.le_of_lt hq) hn hd ht)
  have ha : count xs border*Q ≤ n*n*xs.length := by
    rw [← inventory]
    exact Rounding.union (fails := fun x f => (f x).2 = true)
      (fun _ _ ⟨x,hx⟩ => ⟨x,LocalGraph.pair _,hx⟩) (fun x _ => ambig hq x)
  have hn' : 0 < n := by
    have hz := Nat.le_trans (Nat.mul_le_mul_left (36*Q) (Nat.le_max_left _ _)) hd
    unfold Sharp.floorDeg at hz
    by_cases he : n=0
    · rw [he,Nat.zero_mul] at hz
      have hh := Nat.mul_pos (show 0 < 36*Q by omega) (show 0 < 8*(N.log2+1)+2 by omega)
      omega
    omega
  have hb : count xs border*N^5 ≤ xs.length := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hn' hn')
    rw [Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hf) ha
  refine ⟨hs.1,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  rw [Nat.mul_assoc,Nat.mul_two (List.length _)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hN))
  rw [← Nat.pow_succ]
  apply Nat.le_trans _ (Nat.add_le_add hs.2 hb)
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  unfold Sample.count
  rw [← mplus]
  apply mono
  intro f _
  by_cases ho : ok f
  · by_cases hh : border f
    · simp [hh,Sample.bit];split <;> omega
    have hy : Sure P Q T f := by
      intro g hg
      have he : g = fun x => (f x).1 := by
        funext x
        exact hg x (Bool.eq_false_iff.mpr fun hx => hh ⟨x,hx⟩)
      rw [he];exact ho
    simp [hy]
  · simp [ho,Sample.bit];split <;> omega
end PairLaw
