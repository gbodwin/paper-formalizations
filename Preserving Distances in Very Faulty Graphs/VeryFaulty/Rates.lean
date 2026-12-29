import VeryFaulty.Oracle

/-! Explicit rate transfers for cited inputs. No assumption is made
about the availability of the cited graph families. -/
namespace VeryFaulty.Unit

theorem overhead_one {d : ℕ} (hd : 0 < d) (g : ℕ) :
    overhead d 1 g ≤ 9*(g+3)*d^2 := by
  unfold overhead
  calc
    _ ≤ (g+3)*2*(2*d)^2 + d^2*(g+3) := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      (Nat.mul_le_mul (by rw [pow_one]; exact Nat.le_pow (by decide)) (by omega))
    _ = _ := by ring

theorem overhead_two {d : ℕ} (hd : 0 < d) (g : ℕ) :
    overhead d 2 g ≤ 25*(g+3)*d^3 := by
  unfold overhead
  calc
    _ ≤ (g+3)*3*(2*d)^3 + d^3*(g+3) := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      (Nat.mul_le_mul (Nat.pow_le_pow_right hd (by decide)) (by omega))
    _ = _ := by ring

def factor (C : ℕ) := 1+34*C

theorem two_size {n d e g C : ℕ} (hd : 0 < d) (he : 0 < e)
    (hs : (g+3)*d^2 ≤ C*n) (ht : (g+3)*e^2 ≤ C*n) :
    n + overhead d 1 g + overhead e 1 g ≤ factor C*n := by
  have h := overhead_one hd g
  have k := overhead_one he g
  rw [Nat.mul_assoc 9] at h k
  unfold factor
  rw [Nat.add_mul,one_mul,Nat.mul_assoc]
  omega

theorem three_size {n d e g C : ℕ} (hd : 0 < d) (he : 0 < e)
    (hs : (g+3)*d^2 ≤ C*n) (ht : (g+3)*e^3 ≤ C*n) :
    n + overhead d 1 g + overhead e 2 g ≤ factor C*n := by
  have h := overhead_one hd g
  have k := overhead_two he g
  rw [Nat.mul_assoc 9] at h
  rw [Nat.mul_assoc 25] at k
  unfold factor
  rw [Nat.add_mul,one_mul,Nat.mul_assoc]
  omega

theorem rate {n k N C p q : ℕ} (hn : N ≤ C*n) (hk : n^p ≤ k^q) :
    N^p ≤ C^p*k^q := (Nat.pow_le_pow_left hn p).trans
      (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hk)

variable {V I J R : Type} [Fintype V] [Fintype I] [Fintype J] [DecidableEq V]
  {X : I → V} {Y : J → V} {K : Edges V} {l g k β d e C : ℕ}

/-- For each p, finite exponent (11p−1)/(10p) at the constructed size.
The edge lower bound on the core is an explicit B.3 premise. -/
theorem rate34 (h : Forced K X Y l) (p : ℕ) (_hp : 0 < p)
    (hk : Fintype.card V^(11*p-1) ≤ K.card^(10*p))
    (hd : 0 < d) (he : 0 < e) (hi : Fintype.card I ≤ d) (hj : Fintype.card J ≤ e)
    (hs : 4*d^2 ≤ C*Fintype.card V) (ht : 4*e^2 ≤ C*Fintype.card V) :
    ∃ A : Block, Fintype.card V ≤ Fintype.card A.V ∧ Fintype.card A.V ≤ factor C*Fintype.card V ∧ Clean A.E ∧ A.s ≠ A.t ∧
      ∀ H, FT A.E H one {(A.s,A.t)} 2 0 →
        (Fintype.card A.V)^(11*p-1) ≤ (factor C)^(11*p-1)*H.card^(10*p) := by
  obtain ⟨A,lo,hv,ha,hab,hh⟩ := theorem34_transfer h d e hd he hi hj
  have bound := hv.trans (two_size (g := 1) hd he hs ht)
  exact ⟨A,lo,bound,ha,hab,fun H hf => rate bound (hk.trans (Nat.pow_le_pow_left (hh H hf) _))⟩

theorem rate35 (h : Inner K X Y l g k) (hg : β < g)
    (p q : ℕ) (_hp : 0 < p) (_hq : 0 < q)
    (hk : Fintype.card V^(p+1) ≤ k^p) (hb : Fintype.card V ≤ β^q)
    (hd : 0 < d) (he : 0 < e) (hi : Fintype.card I ≤ d) (hj : Fintype.card J ≤ e)
    (hs : (g+3)*d^2 ≤ C*Fintype.card V) (ht : (g+3)*e^2 ≤ C*Fintype.card V) :
    ∃ A : Block, Fintype.card V ≤ Fintype.card A.V ∧ Fintype.card A.V ≤ factor C*β^q ∧ Clean A.E ∧ A.s ≠ A.t ∧
      ∀ H, FT A.E H one {(A.s,A.t)} 2 β →
        (Fintype.card A.V)^(p+1) ≤ (factor C)^(p+1)*H.card^p := by
  obtain ⟨A,lo,hv,ha,hab,hh⟩ := theorem35_transfer h hg d e hd he hi hj
  have bound := hv.trans (two_size hd he hs ht)
  exact ⟨A,lo,bound.trans (Nat.mul_le_mul_left _ hb),ha,hab,
    fun H hf => rate bound (hk.trans (Nat.pow_le_pow_left (hh H hf) _))⟩

theorem rate36 [Fintype R] [DecidableEq R] {G : (R → Bool) → Edges V} {x : R → I} {y : R → J}
    (h : Code G X Y x y l g) (hg : 2*β < g)
    (p q : ℕ) (_hp : 0 < p) (_hq : 0 < q)
    (hk : Fintype.card V^(p+1) ≤ (Fintype.card R)^p) (hb : Fintype.card V ≤ β^q)
    (hd : 0 < d) (he : 0 < e) (hi : Fintype.card I ≤ d) (hj : Fintype.card J ≤ e^2)
    (hs : (g+3)*d^2 ≤ C*Fintype.card V) (ht : (g+3)*e^3 ≤ C*Fintype.card V) :
    ∃ A : Frame V I J, Fintype.card A.N ≤ factor C*β^q ∧ A.s ≠ A.t ∧
      (∀ b, Clean (A.graph (G b))) ∧
      ∀ (State : Type) [Fintype State] (bits : ℕ), Fintype.card State < 2^(bits+1) →
        ∀ (enc : Edges A.N → State) (dec : State → Edges A.N → Set ℕ),
          (∀ b, Approx enc dec (A.graph (G b)) A.s A.t 3 β) →
          (Fintype.card A.N)^(p+1) ≤ (factor C)^(p+1)*bits^p := by
  obtain ⟨A,hv,ha,hab,hh⟩ := theorem36_transfer h hg d e hd he hi hj
  have bound := hv.trans (three_size hd he hs ht)
  exact ⟨A,bound.trans (Nat.mul_le_mul_left _ hb),ha,hab,
    fun State _ bits hsize enc dec ok => rate bound
      (hk.trans (Nat.pow_le_pow_left (hh State bits hsize enc dec ok) _))⟩
end VeryFaulty.Unit
