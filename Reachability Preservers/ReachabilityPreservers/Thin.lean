import ReachabilityPreservers.Tail
namespace ReachabilityPreservers.Thin
open Finset

def levels (n : ℕ) := 2*bits n
def block (n k c : ℕ) := k+(c+6)*bits n
def factor (n c : ℕ) := 3*(c+7)*(bits n)^2

theorem risk {n m p : ℕ} (mh : m ≤ n^2) (ph : p ≤ n^2) (k c : ℕ) :
    n^c*((m*levels n+1)*(p*2^k)) ≤ 2^block n k c := by
  have N : n ≤ 2^bits n := (Nat.lt_pow_succ_log_self (by decide) n).le
  have a : n^2 ≤ 2^levels n := by
    unfold levels
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left N _
  have t : m*levels n+1 ≤ 2^levels n * 2^levels n := by
    have l := Nat.mul_le_mul (mh.trans a) (le_refl (levels n))
    have f : 1 ≤ (2:ℕ)^levels n := Nat.pow_pos (by decide)
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := levels n)))
    rw [Nat.mul_succ]
    exact Nat.add_le_add l f
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left N _)
    (Nat.mul_le_mul t (Nat.mul_le_mul_right _ (ph.trans a)))).trans
  unfold levels block
  rw [← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
  exact le_of_eq (by congr 1; ring)

theorem scaling {k : ℕ} (hk : 1 ≤ k) (n c : ℕ) :
    (levels n+1)*block n k c ≤ factor n c*k := by
  have h : 1 ≤ bits n := Nat.succ_pos _
  have u : block n k c ≤ (c+7)*bits n*k := by
    unfold block
    calc
      _ ≤ bits n*k + (c+6)*bits n*k :=
        Nat.add_le_add (Nat.le_mul_of_pos_left _ h) (Nat.le_mul_of_pos_right _ hk)
      _ = _ := by ring
  exact (Nat.mul_le_mul (show levels n+1 ≤ 3*bits n by unfold levels; omega) u).trans
    (by unfold factor; apply le_of_eq; ring)

theorem factor_bound {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (c : ℕ) :
    factor n c ^ d ≤ ((3*(c+7))^d * (2*d)^(2*d))*n := by
  rw [factor,mul_pow,← pow_mul,mul_assoc ((3*(c+7))^d)]
  exact Nat.mul_le_mul_left _ (log_absorb hn (by positivity))

variable {V : Type*} [LinearOrder V] [Fintype V] {G H P : Graph V}

omit [LinearOrder V] in
theorem cap (G : Graph V) : G.card ≤ (Fintype.card V)^2 := by
  simpa [Fintype.card_prod,sq] using card_le_univ G

def sample (G P : Graph V) (k c : ℕ) :=
  let n := Fintype.card V
  law G P k (levels n) (block n k c) 0 (G.card*levels n+1) (fun _ => 0)

/-- A direct finite replacement for Lemma 2. The graph and demands,
threshold and failure exponent are the only inputs. -/
theorem lemma_two (opt : Preserves G H P) (k c : ℕ) :
    let n := Fintype.card V
    let Y := sample G P k c
    0 < Y.card ∧ (∀ A ∈ Y, ThinOK G P A k) ∧
    n^c * overload ((levels n+1)*block n k c*H.card) Y ≤ Y.card := by
  let n := Fintype.card V
  let b := levels n
  let r := block n k c
  let f := G.card*b+1
  have size : G.card ≤ 2^b := by
    apply (cap G).trans
    unfold b levels
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) n).le _
  have a := initial size H
  have t := cardinal k r f opt a
  have q := chance k r f opt a (by unfold f; omega)
  have u := risk (cap G) (cap P) k c
  change 0 < (law G P k b r 0 f (fun _ => 0)).card ∧ _ ∧ _ ≤
    (law G P k b r 0 f (fun _ => 0)).card
  rw [t]
  refine ⟨total_pos _ _ _ _,feasible k r f opt a,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^r by positivity)
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ q).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ u

end ReachabilityPreservers.Thin
