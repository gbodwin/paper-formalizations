prelude
import Failure38
namespace Band38
open LocalGraph JointCover Sample PairLaw Rounding

variable {P Q S R n : Nat}

def shared (P Q S R : Nat) :=
  List.replicate (P*R) (true,true) ++ List.replicate (Q*S-P*R) (false,true) ++
  List.replicate (Q*(R-S)) (false,false)

theorem projections (hp : P ≤ Q) (hs : S ≤ R) (cmp : P*R ≤ Q*S) :
    Marginal (shared P Q S R) Prod.fst R (toss P Q) ∧
    Marginal (shared P Q S R) Prod.snd Q (toss S R) := by
  have pr := Nat.mul_le_mul_right R hp
  have eq : Q*S-P*R + Q*(R-S) = R*(Q-P) := by
    rw [Nat.mul_sub,Nat.mul_sub R,Nat.mul_comm R Q,Nat.mul_comm R P]
    have := Nat.mul_le_mul_left Q hs
    omega
  have ea : P*R+(Q*S-P*R) = Q*S := by omega
  constructor
  · refine ⟨rfl,?_⟩
    intro w
    simp only [shared,toss,PairLaw.append,rep]
    rw [Nat.add_assoc,← Nat.add_mul,eq,Nat.mul_add R,← Nat.mul_assoc,Nat.mul_comm R P,Nat.mul_assoc R]
  · refine ⟨rfl,?_⟩
    intro w
    simp only [shared,toss,PairLaw.append,rep]
    rw [← Nat.add_mul,ea,Nat.mul_add Q,Nat.mul_assoc,Nat.mul_assoc Q (R-S)]

def Le (f g : State n) := ∀ e, f e = true → g e = true

theorem relate (hp : P ≤ Q) (hs : S ≤ R) (cmp : P*R ≤ Q*S) (hq : 0 < Q) (hr : 0 < R)
    {p q : State n → Prop} {K J : Nat}
    (up : Bool)
    (h : ∀ f g, Le f g → if up then p f → q g else q g → p f) :
    let u := count (ER n P Q) p*K ≤ (ER n P Q).length*J
    let v := count (ER n S R) q*K ≤ (ER n S R).length*J
    if up then (v → u) else (u → v) := by
  obtain ⟨lo,hi⟩ := projections hp hs cmp
  let X := draw (false,false) (shared P Q S R) (allPairs n)
  have trans {t : Seed → Bool} {a b d : Nat}
      (m : Marginal (shared P Q S R) t d (toss a b)) (hd : 0 < d)
      (s : State n → Prop) :
      count X (fun f => s (fun e => t (f e)))*K ≤ X.length*J ↔
      count (ER n a b) s*K ≤ (ER n a b).length*J := by
    have ht := product m (allPairs n) (fun f => bit (s f))
    have hl := product m (allPairs n) (fun _ => 1)
    simp only [mconst,Nat.mul_one] at hl
    change count X (fun f => s (fun e => t (f e))) = d ^ (allPairs n).length * count (ER n a b) s at ht
    rw [ht]
    rw [show X.length = _ from hl,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left_iff (Nat.pow_pos hd)
  have le (f : E n → Seed) (hf : f ∈ X) : Le (fun e => (f e).1) (fun e => (f e).2) := by
    intro e
    have he := valid hf e (pair _)
    simp only [shared,List.mem_append,List.mem_replicate] at he
    rcases he with ((⟨_,he⟩|⟨_,he⟩)|⟨_,he⟩) <;> simp [he]
  have left := trans lo hr p
  have right := trans hi hq q
  cases up <;> simp only [Bool.false_eq_true,↓reduceIte] at h ⊢
  · intro bound
    apply right.mp
    apply Nat.le_trans _ (left.mpr bound)
    apply Nat.mul_le_mul_right
    apply mono
    intro f hf
    by_cases hl : q (fun e => (f e).2)
    · rw [yes hl,yes (h _ _ (le f hf) hl)];exact Nat.le_refl _
    · rw [no hl]; omega
  · intro bound
    apply left.mp
    apply Nat.le_trans _ (right.mpr bound)
    apply Nat.mul_le_mul_right
    apply mono
    intro f hf
    by_cases hl : p (fun e => (f e).1)
    · rw [yes hl,yes (h _ _ (le f hf) hl)];exact Nat.le_refl _
    · rw [no hl]; omega
end Band38
