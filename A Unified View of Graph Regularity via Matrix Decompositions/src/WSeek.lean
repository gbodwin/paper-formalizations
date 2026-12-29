import WPass
namespace GraphRegularity.Machine.WL
open Cost Expr Algorithmic
variable {n k : ℕ} {A : MatrixQ n} {τ ε : ℚ}
def lengthCost (n k κ U : ℕ) := trials n*passTicks n (slate n k) κ U

variable [NeZero n]
def wordSeek (q : OracleQ n) (κ U : ℕ) (ha : Sized k A) (ht : Bits k (τ:ℝ)) :
    (t r : ℕ) → t+r ≤ n^2+1 →
    Bill (seek A τ q (order n) κ U t r).1 (t*lengthCost n k κ U)
  | 0,_,_ => ⟨none,0,rfl,Nat.zero_le _⟩
  | t+1,r,h => by
    have c := slate_room n k
    have hb : playBits n (trials n*n) ≤ slate n k := Nat.le_add_left _ _
    let a := outerWord q κ U (ha.mono ((Nat.le_add_right _ _).trans c.hk)) ht c hb r
      (by omega) (trials n) 0 0 (fun _ => ⟨0,le_rfl,by simp⟩) (by omega)
    match e : a.out with
    | some D =>
      exact ⟨some D,a.ticks,by rw [seek,← a.exactOut,e],
        by rw [Nat.succ_mul]; exact a.within.trans (Nat.le_add_left _ _)⟩
    | none =>
      let y := wordSeek q κ U ha ht t (r+1) (by omega)
      exact ⟨y.out,a.ticks+y.ticks,by rw [seek,← a.exactOut,e,y.exactOut],
        by rw [Nat.succ_mul,add_comm (t*_ )]; exact Nat.add_le_add a.within y.within⟩

def tauE (A : MatrixQ n) (ε : ℚ) (κ : ℕ) :=
  binary .div (binary .mul (.lit ε)
    (binary .div (collect fun i => collect fun j => .lit (A (i,j))) (.lit 2)))
    (binary .mul (.lit 2) (binary .plus (binary .mul (.lit 4) (.lit κ)) (.lit 1)))

def initialBits (k κ : ℕ) := k+κ+4
def tauOps (n : ℕ) := sumOps n + 6
def tauBits (n k κ : ℕ) := Expr.width (tauOps n) (initialBits k κ)

omit [NeZero n] in
theorem tau_ok (κ : ℕ) (ha : Sized k A) (he : Bits k (ε:ℝ)) :
    Valid (initialBits k κ) (tauOps n) (tauE A ε κ) := by
  let b := initialBits k κ
  have h2 : Bits b ((2:ℚ):ℝ) := by simpa using natBit (show 2 ≤ b by unfold b initialBits; omega)
  have h4 : Bits b ((4:ℚ):ℝ) := by simpa using natBit (show 4 ≤ b by unfold b initialBits; omega)
  have h : k ≤ b := by unfold b initialBits; omega
  have s := collectBudget (n := n) (b := b) (k := n)
    (fun i => collect fun j => .lit (A (i,j))) (fun i => by
      simpa using collectBudget (k := 0) (b := b) (fun j => .lit (A (i,j)))
        (fun j => ⟨(ha _).mono h,le_rfl⟩))
  refine ⟨⟨⟨he.mono h,s.1,h2⟩,h2,⟨h4,natBit (by unfold initialBits; omega)⟩,oneBit⟩,?_⟩
  have e := s.2
  simp only [tauE,tauOps,sumOps,ops]
  omega

omit [NeZero n] in
theorem tau_eq (A : MatrixQ n) (ε : ℚ) (κ : ℕ) :
    (tauE A ε κ).value = threshold A ε κ := by
  simp only [tauE,threshold,Expr.value,eval,collected,Fintype.sum_prod_type]

def searchTicks (n k κ U : ℕ) :=
  price (initialBits k κ) (tauOps n) + n*lengthCost n (tauBits n k κ) κ U

def wordStart (q : OracleQ n) (κ U : ℕ) (ha : Sized k A) (he : Bits k (ε:ℝ)) :
    Bill (start A ε q (order n) κ U).1 (searchTicks n k κ U) := by
  let v := runE _ (tau_ok κ ha he)
  have ht : Bits (tauBits n k κ) (v.out:ℝ) := by
    rw [v.exactOut]
    have f := tau_ok κ ha he
    exact (Expr.valBits f.1).mono (by unfold tauBits Expr.width; gcongr; exact f.2)
  have h : k ≤ tauBits n k κ := by unfold tauBits Expr.width initialBits; omega
  let t := wordSeek q κ U (ha.mono h) ht n 1
    (Nat.add_le_add_right (Nat.le_self_pow (by decide) _) _)
  exact ⟨t.out,v.ticks+t.ticks,by rw [t.exactOut,v.exactOut,tau_eq]; rfl,
    Nat.add_le_add v.within t.within⟩

end GraphRegularity.Machine.WL
