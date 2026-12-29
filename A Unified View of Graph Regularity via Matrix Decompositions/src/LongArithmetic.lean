import OracleTime
/-! Natural-word implementation. A count is a number of data operations:
shift by one, read low bit, compare, add, subtract. Packing, control flow
and ghost counters are excluded. No general multiplication, quotient or
gcd is used in the algorithms. The fuel is a public word width. -/
namespace GraphRegularity.Machine
abbrev Timed (α : Type) := α × ℕ

def times : ℕ → ℕ → ℕ → Timed ℕ
  | 0, _, _ => (0,0)
  | k+1, x, y =>
    let v := times k (x/2) y
    if x%2 = 0 then (v.1+v.1,v.2+4) else (v.1+v.1+y,v.2+5)

def split : ℕ → ℕ → ℕ → Timed (ℕ × ℕ)
  | 0, _, _ => ((0,0),0)
  | k+1, x, d =>
    let v := split k (x/2) d
    let q := v.1.1+v.1.1
    let r := v.1.2+v.1.2+x%2
    if r < d then ((q,r),v.2+6) else ((q+1,r-d),v.2+8)

theorem half {x k : ℕ} (h : x < 2^(k+1)) : x/2 < 2^k := by rw [pow_succ] at h; omega

theorem times_spec {k x : ℕ} (h : x < 2^k) (y : ℕ) :
    (times k x y).1 = x*y ∧ (times k x y).2 ≤ 5*k := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at h
    simp [times,show x = 0 by omega]
  | succ k ih =>
    obtain ⟨e,c⟩ := ih (half h)
    rw [times]; split
    · rw [show x*y = x/2*y+x/2*y by rw [← add_mul]; congr 1; omega]
      exact ⟨by rw [e],by omega⟩
    · have f : x/2*y+x/2*y+y = x*y := by
        rw [← add_mul,← Nat.succ_mul]; congr 1; omega
      exact ⟨by simp only [e,f],by omega⟩

theorem split_spec {k x d : ℕ} (h : x < 2^k) (hd : 0 < d) :
    (split k x d).1 = (x/d,x%d) ∧ (split k x d).2 ≤ 8*k := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at h
    simp [split,show x = 0 by omega]
  | succ k ih =>
    obtain ⟨e,c⟩ := ih (half h)
    have m := Nat.mod_lt (x/2) hd
    have g := Nat.mod_add_div (x/2) d
    rw [split]; rw [e]; dsimp only; split
    · constructor
      · symm
        have g' := (Nat.div_mod_unique (a := x) (c := x/2%d+x/2%d+x%2) (d := x/2/d+x/2/d) hd).mpr
          ⟨by rw [mul_add]; omega,by omega⟩
        exact Prod.ext g'.1 g'.2
      · omega
    · have g' := (Nat.div_mod_unique (a := x) (c := x/2%d+x/2%d+x%2-d)
          (d := x/2/d+x/2/d+1) hd).mpr ⟨by rw [mul_add,mul_add,mul_one]; omega,by omega⟩
      exact ⟨Prod.ext g'.1.symm g'.2.symm,by omega⟩

/-- Each pair of Euclidean remainders at least halves the second operand. -/
def common (width : ℕ) : ℕ → ℕ → ℕ → Timed ℕ
  | 0, a, _ => (a,0)
  | k+1, a, b =>
    if b = 0 then (a,1) else
    let r := split width a b
    if r.1.2 = 0 then (b,r.2+2) else
    let s := split width b r.1.2
    let v := common width k r.1.2 s.1.2
    (v.1, v.2+r.2+s.2+2)

theorem shrink {b r : ℕ} (hp : 0 < r) (hb : r < b) : 2*(b%r) ≤ b := by
  have h := Nat.mod_lt b hp
  have g : b%r ≤ b-r := by rw [Nat.mod_eq_sub_mod hb.le]; exact Nat.mod_le _ _
  omega

theorem common_spec {w k a b : ℕ} (h : k ≤ w) (ha : a < 2^w) (hb : b < 2^k) :
    (common w k a b).1 = a.gcd b ∧ (common w k a b).2 ≤ k*(16*w+2) := by
  induction k generalizing a b with
  | zero =>
    rw [pow_zero] at hb
    simp [common,show b = 0 by omega]
  | succ k ih =>
    rw [common]
    split
    · subst b; rw [Nat.gcd_zero_right,Nat.succ_mul]; exact ⟨rfl,by omega⟩
    rename_i hne
    obtain ⟨e,t⟩ := split_spec ha (Nat.pos_of_ne_zero hne)
    have eb : a.gcd b = b.gcd (a%b) := by
      rw [Nat.gcd_comm a b,Nat.gcd_rec b a,Nat.gcd_comm (a%b)]
    have hw := hb.trans_le (Nat.pow_le_pow_right (by decide) h)
    dsimp only; rw [e]; dsimp only
    rw [eb,Nat.succ_mul]
    split
    · rename_i hz
      rw [hz,Nat.gcd_zero_right]; exact ⟨rfl,by omega⟩
    rename_i hn
    have hp := Nat.pos_of_ne_zero hn
    have l := Nat.mod_lt a (Nat.pos_of_ne_zero hne)
    obtain ⟨u,v⟩ := split_spec hw hp
    have cut := shrink hp l
    rw [pow_succ] at hb
    obtain ⟨eq,c⟩ := ih (Nat.le_of_succ_le h) (l.trans hw) (show b%(a%b) < 2^k by omega)
    rw [u]; dsimp only
    rw [eq,Nat.gcd_comm b (a%b),Nat.gcd_rec (a%b) b,Nat.gcd_comm (b%(a%b))]
    exact ⟨rfl,by omega⟩

end GraphRegularity.Machine
