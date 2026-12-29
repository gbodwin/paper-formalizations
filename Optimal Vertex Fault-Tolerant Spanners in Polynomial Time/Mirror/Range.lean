import Mirror.Family
namespace PolynomialVFT.Mirror
open Generate.Field
variable {P q D L t d B p r n : ℕ}

theorem room (hp : 2 ≤ P) (hB : P ≤ 3*B) (hw : 3*q ≤ 2*P)
    (he : D = d+1+t) (hl : P ≤ 2^L) (ht : 2*L*t+4 ≤ D) :
    q^D ≤ P^d*B := by
  have h0 : q^2*2 ≤ P^2 := by nlinarith only [Nat.pow_le_pow_left hw 2,Nat.zero_le (P^2)]
  have h1 : (q^D)^2*2^D ≤ (P^D)^2 := by
    have h := Nat.pow_le_pow_left h0 D
    rwa [mul_pow,← pow_mul,← pow_mul,mul_comm 2 D,pow_mul q,pow_mul P] at h
  have h2 : 3^2*(P^t)^2 ≤ 2^D := by
    calc
      _ ≤ 2^4*((2^L)^t)^2 := Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left hl t) 2)
      _ ≤ _ := by
        rw [← pow_mul,← pow_mul,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by nlinarith only [ht])
  have h3 : ((3*q^D)*(P^t))^2 ≤ (P^(d+1)*P^t)^2 := by
    rw [← pow_add,← he]
    refine le_trans ?_ ((Nat.mul_le_mul_left _ h2).trans h1)
    exact le_of_eq (by ring)
  have h4 := le_of_not_gt (fun h => (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).not_ge h3)
  have h5 := Nat.le_of_mul_le_mul_right h4 (by positivity : 0 < P^t)
  rw [pow_succ] at h5
  nlinarith only [h5,Nat.mul_le_mul_left (P^d) hB]

def Band (P q D : ℕ) :=
  (2*q-P)*(D-1) ≤ P ∨ (2*q-P)*(2*Nat.clog 2 P+2) ≤ P

theorem select (hp : 2 ≤ P) (hB : P ≤ 3*B) (hq : P < 2*q) (hd : 4 ≤ D)
    (hw : Band P q D) :
    ∃ d, 1 ≤ d ∧ d ≤ D ∧ q ≤ 2*B ∧ q^D ≤ P^d*B ∧ 2*q*d ≤ D*P := by
  let L := Nat.clog 2 P
  have hl : P ≤ 2^L := Nat.le_pow_clog (by decide) P
  have hL : 0 < L := Nat.clog_pos (by decide) hp
  have he : 2*q = P+(2*q-P) := by omega
  rcases hw with h|h
  · have ht := (Nat.mul_le_mul_left (2*q-P) (by omega : 3 ≤ D-1)).trans h
    refine ⟨D-1,by omega,by omega,by omega,
      room (t:=0) hp hB (by omega) (by omega) hl (by omega),?_⟩
    nlinarith only [h,Nat.mul_le_mul_right (D-1) he.le,
        Nat.mul_le_mul_left P (by omega : D-1+1 ≤ D)]
  · change (2*q-P)*(2*L+2) ≤ P at h
    have ht := (Nat.mul_le_mul_left (2*q-P) (by omega : 3 ≤ 2*L+2)).trans h
    let t := (D-4)/(2*L)
    have ha : t ≤ D-4 := Nat.div_le_self _ _
    have hb : 2*L*t ≤ D-4 := Nat.mul_div_le _ _
    have hc : D-4 < 2*L*(t+1) := Nat.lt_mul_div_succ _ (by omega)
    let d := D-1-t
    have hd1 : D = d+1+t := by unfold d; omega
    have hd2 : d ≤ D-1 := Nat.sub_le _ _
    have hd3 : d ≤ (2*L+2)*(t+1) := by
      have := Nat.zero_le t
      nlinarith only [hd1,hc,this,(by omega : D-4+4 = D)]
    refine ⟨d,by omega,by omega,by omega,room hp hB (by omega) hd1 hl (by omega),?_⟩
    nlinarith only [Nat.mul_le_mul_left (2*q-P) hd3,Nat.mul_le_mul_right (t+1) h,
      Nat.mul_le_mul_right d he.le,Nat.mul_le_mul_left P hd1.ge]

theorem range_exact [Fact p.Prime] [NeZero q] (hp : 3 ≤ p) (hr : 1 ≤ r ∨ 5 ≤ p)
    (hq : p^(r+1) < 2*q) (hD : D = Nat.clog q n) (hd : 4 ≤ D)
    (hw : Band (p^(r+1)) q D) :
    ∃ d, 1 ≤ d ∧ d ≤ D ∧ ∃ T : Tensor (r+1), Meets p r q n D d T := by
  have hp' : 2 ≤ p^(r+1) := (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) _)
  have hb : p^(r+1) ≤ 3*spanSize p r (p/2) := by
    rw [pow_succ,spanSize]
    nlinarith only [Nat.mul_le_mul_left (p^r) (by omega : p ≤ 3*(p/2))]
  obtain ⟨d,h1,h2,h3,h4,h5⟩ := select hp' hb hq hd hw
  have hq' : 1 < q := by omega
  have hn := (Nat.lt_clog_iff_pow_lt hq').mp (by omega : 2 < Nat.clog q n)
  have hL : spanSize p r (p/2) < q := by
    rw [spanSize]
    rw [pow_succ] at hq
    have := Nat.mul_le_mul_left (p^r) (show 2*(p/2) ≤ p by omega)
    nlinarith only [this,hq]
  have hB : 2 ≤ spanSize p r (p/2) := by
    rcases hr with hr|hr
    · exact (show 2 ≤ p by omega).trans ((Nat.le_self_pow (by omega : r ≠ 0) p).trans
        (Nat.le_mul_of_pos_right _ (by omega)))
    · exact (show 2 ≤ p/2 by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hn' : q ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) q).trans hn.le
  exact ⟨d,h1,h2,criterion hp h1 h2 hq h3 hn' hB (by nlinarith)
    ((Nat.le_pow_clog hq' n).trans (by rwa [← hD])) h5⟩

end PolynomialVFT.Mirror
