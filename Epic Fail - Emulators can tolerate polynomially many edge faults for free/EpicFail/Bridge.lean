import EpicFail.OddBudget
import EpicFail.SCUM

/-! Numerical reduction for general odd k. -/
namespace EpicFail.Odd
variable {n k h q f t j C b : ℕ}

/-- The admissible dispersion inequality, stated with the chosen branching
factor q. The constant can depend on the fixed stretch parameter k. -/
def Dispersion (n k h f C j q t : ℕ) :=
  t^2 ≤ n^2 * (t + C*j*(f^k*q^(k-3) + f^(h+1)*q^(k-2)))

theorem from_power {a z : ℕ} (ha : 0 < a) (hq : q^a ≤ C*n*z)
    (hb : n^(a+1)*z ≤ b^a) : n*q ≤ C*b := by
  have le : (n*q)^a ≤ (C*b)^a := by
    calc
      _ = n^a*q^a := by rw [mul_pow]
      _ ≤ n^a*(C*n*z) := Nat.mul_le_mul_left _ hq
      _ = C*(n^(a+1)*z) := by rw [pow_succ]; ring
      _ ≤ C^a*b^a := Nat.mul_le_mul (Nat.le_self_pow ha.ne' _) hb
      _ = _ := by rw [mul_pow]
  exact le_of_not_gt fun h => (Nat.pow_lt_pow_left h ha.ne').not_ge le

theorem combine (hn : 0 < n) (hk : 3 ≤ k) (hc : 0 < C) (hq : 0 < q)
    (hj : n*q ≤ j) (lower : j*q^(k-1) ≤ 2*t) (upper : Dispersion n k h f C j q t)
    (budget : Budget n f k (h+1) b) : n*q ≤ (16*C)*b := by
  obtain ⟨base,first,second,_⟩ := budget
  have pos : 0 < j := (Nat.mul_pos hn hq).trans_le hj
  have low := (Nat.mul_le_mul_right (q^(k-1)) hj).trans lower
  rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)] at low
  rcases le_or_gt t (2*n^2) with ht|ht
  · have small : q^k ≤ (16*C)*n*1 := by
      apply Nat.le_of_mul_le_mul_left _ hn
      calc
        _ ≤ 2*(2*n^2) := low.trans (Nat.mul_le_mul_left _ ht)
        _ = 4*n^2 := by ring
        _ ≤ (16*C)*n^2 := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    exact from_power (by omega : 0 < k) small (by simpa using base)
  let A := f^k*q^(k-3)
  let B := f^(h+1)*q^(k-2)
  have large : t^2 ≤ 2*n^2*(C*j*(A+B)) := by
    change t^2 ≤ n^2 * (t + C*j*(A+B)) at upper
    have le := Nat.mul_le_mul_right t ht.le
    linarith only [le,upper]
  have pre : q^(2*k-1) ≤ 8*C*n*(A+B) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hn pos)
    calc
      (n*j)*q^(2*k-1) = (n*q)*j*(q^(k-1))^2 := by
        rw [← pow_mul, show 2*k-1 = (k-1)*2+1 by omega,pow_succ]; ring
      _ ≤ j*j*(q^(k-1))^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj)
      _ = (j*q^(k-1))^2 := by ring
      _ ≤ (2*t)^2 := Nat.pow_le_pow_left lower 2
      _ = 4*t^2 := by ring
      _ ≤ 4*(2*n^2*(C*j*(A+B))) := Nat.mul_le_mul_left _ large
      _ = _ := by ring
  rcases le_total B A with h1|h2
  · have bound : q^(k+2) ≤ 16*C*n*f^k := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hq (k-3))
      rw [← pow_add, show k+2+(k-3) = 2*k-1 by omega]
      exact pre.trans ((Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 A)).trans
        (by unfold A; apply le_of_eq; ring))
    exact from_power (by omega : 0 < k+2) bound first
  · have bound : q^(k+1) ≤ 16*C*n*f^(h+1) := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hq (k-2))
      rw [← pow_add, show k+1+(k-2) = 2*k-1 by omega]
      exact pre.trans ((Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 B)).trans
        (by unfold B; apply le_of_eq; ring))
    exact from_power (by omega : 0 < k+1) bound second


def collisions {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Fintype Y]
    (S : Finset X) (endpoints : X → Y) :=
  ∑ p : Y, ((S.filter fun x => endpoints x = p).offDiag).card

theorem second_moment {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Fintype Y]
    (S : Finset X) (endpoints : X → Y) :
    S.card^2 ≤ Fintype.card Y * (S.card + collisions S endpoints) := by
  let fiber := fun p => S.filter fun x => endpoints x = p
  have eq : ∑ p, (fiber p).card = S.card := by
    simpa [fiber] using S.sum_card_fiberwise_eq_card_filter Finset.univ endpoints
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y)
    (fun _ => (1:ℕ)) (fun p => (fiber p).card)
  simp only [one_pow,one_mul,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,eq] at h
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  unfold collisions
  rw [← eq,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  rw [Finset.offDiag_card,sq]
  unfold fiber
  omega

abbrev Record (V : Type*) := (_e : Sym2 V) × (List V × List V)

noncomputable def endpoints {V : Type*} (a : Record V) : V × V :=
  (a.2.1.getLastD (Three.ends a.1).1, a.2.2.getLastD (Three.ends a.1).2)

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {m D : ℕ}

/-- Explicit remaining meet-count hypothesis, without suppressing constants. -/
def MeetBound (H : Edges V) (r : Sym2 V → ℕ) (B : Blocks V) (h f C q : ℕ) :=
  ∀ P : Sym2 V → Finset (List V × List V),
    (∀ e ∈ H, ∀ p ∈ P e, SCUM H r B h (Three.ends e).1 (Three.ends e).2 p.1 p.2) →
    collisions (H.sigma P) endpoints ≤ C * H.card *
      (f^(2*h+1)*q^(2*h+1-3) + f^(h+1)*q^(2*h+1-2))

/-- Conditional bridge only. The structural dispersion input has to be proved
for the cleaned graph before drawing a general odd stretch conclusion. -/
theorem size_of_meets (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set (Sym2 V)))
    (bound : ∀ e ∈ H, (partners B e).card ≤ m) (hd : 2*Fintype.card V*D ≤ H.card)
    (cap : 2*m+2+(2*m+2)*h+q ≤ D) (hn : 0 < Fintype.card V) (hh : 1 ≤ h)
    (hc : 0 < C) (hq : 0 < q) (hj : H.card ≤ C*Fintype.card V*q)
    (budget : Budget (Fintype.card V) f (2*h+1) (h+1) b)
    (meet : MeetBound H r B h f C q) : H.card ≤ C*(16*C)*b := by
  obtain ⟨P,valid,hl⟩ := counting simple hi bound hd cap
  have upper := second_moment (H.sigma P) endpoints
  rw [Fintype.card_prod,← sq] at upper
  have hdisp : Dispersion (Fintype.card V) (2*h+1) h f C H.card q (H.sigma P).card :=
    upper.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (meet P valid) _))
  have dn : Fintype.card V*q ≤ H.card := by
    refine le_trans ?_ hd
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (show q ≤ D by omega)).trans (by omega)
  rw [← Finset.card_sigma] at hl
  have le := combine hn (by omega) hc hq dn hl hdisp budget
  rw [mul_assoc] at hj ⊢
  exact hj.trans (Nat.mul_le_mul_left _ le)

end EpicFail.Odd
