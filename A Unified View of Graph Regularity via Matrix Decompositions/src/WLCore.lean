import PivotMeter

namespace GraphRegularity.Machine.WL
open Cost Expr
variable {n b k : ℕ}

/-- The answer is computed by the program. Its specification and price
bound are erased. Charge the actual scalar loops and use a proved upper
charge for a pivot scan (whose independent audit can stop earlier). -/
structure Bill {α : Type} (v : α) (cap : ℕ) where
  out : α
  ticks : ℕ
  exactOut : out = v
  within : ticks ≤ cap

def tab {f : DistQ n} {k : ℕ} (p : ∀ i, Bill (f i) k) : Bill f (n*k) := by
  let a := Vector.ofFn (fun i => ((p i).out,(p i).ticks))
  refine ⟨fun i => a[i].1, ((List.finRange n).map fun i => a[i].2).sum,?_,?_⟩
  · funext i; simp [a,(p i).exactOut]
  · have t := list_charge (List.finRange n) (fun i => a[i].2) (a := k)
      (fun i _ => by simpa [a] using (p i).within)
    rwa [List.length_finRange] at t

def Valid (b k : ℕ) (e : Expr) := Small b e ∧ e.ops ≤ k
def w (b k : ℕ) := Expr.width k b + 1
def price (b k : ℕ) := k*scalarTime (w b k)
def rounding (b k : ℕ) := price b k + (8*w b k+4)

def runE (e : Expr) (h : Valid b k e) : Bill e.value (price b k) := by
  have a := Expr.run_ok h.1 (w := Expr.width k b) (by unfold Expr.width; gcongr; exact h.2)
  exact ⟨asRat (Expr.run (w b k) e).1 a.1,(Expr.run (w b k) e).2,
    asRat_ok _,a.2.trans (Nat.mul_le_mul_right _ h.2)⟩

def floorE (e : Expr) (h : Valid b k e) : Bill (⌊e.value⌋₊:ℚ) (rounding b k) := by
  have a := Expr.amount_ok h.1 (w := Expr.width k b) (by unfold Expr.width; gcongr; exact h.2)
  let t := Expr.amount (w b k) e
  exact ⟨t.1.1,t.2,congrArg (fun p : ℕ × ℕ => (p.1:ℚ)) a.1,
    a.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.2) _)⟩

def ceilE (e : Expr) (h : Valid b k e) : Bill ⌈e.value⌉₊ (rounding b k) := by
  have a := Expr.amount_ok h.1 (w := Expr.width k b) (by unfold Expr.width; gcongr; exact h.2)
  let t := Expr.amount (w b k) e
  exact ⟨t.1.2,t.2,congrArg Prod.snd a.1,
    a.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.2) _)⟩

def Sized {I : Type} (b : ℕ) (p : I → ℚ) := ∀ i, Bits b (p i:ℝ)
def Scores (k : ℕ) (p : DistQ n) := ∀ i, ∃ r : ℕ, r ≤ k ∧ p i = r

theorem Scores.bits {x : DistQ n} (h : Scores k x) (le : k ≤ b) : Sized b x := by
  intro i
  obtain ⟨r,t,u⟩ := h i
  rw [u,Rat.cast_natCast]; exact Bits.nat (t.trans le)

theorem natBit {a : ℕ} (g : a ≤ b) : Bits b ((a:ℚ):ℝ) := by
  rw [Rat.cast_natCast]; exact Bits.nat g

theorem oneBit : Bits b ((1:ℚ):ℝ) := by rw [Rat.cast_one]; exact Bits.one

def flat (n : ℕ) : Expr := binary .div (.lit 1) (.lit n)
theorem flat_ok (hn : n ≤ b) : Valid b 1 (flat n) := ⟨⟨oneBit,natBit hn⟩,le_rfl⟩
def unif (hn : n ≤ b) : Bill (uniform n) (n*price b 1) :=
  tab (f := uniform n) fun _ => runE _ (flat_ok hn)

def sumE (x : DistQ n) := collect fun i => .lit (x i)
theorem sum_ok {x : DistQ n} (hx : Sized b x) : Valid b n (sumE x) := by
  have t := collectBudget (b := b) (k := 0) (fun i => .lit (x i)) (fun i => ⟨hx i,le_rfl⟩)
  simpa [Valid,sumE] using t

def playCost (n b : ℕ) := price b n + 1 + n*price b (n+1) + n*price b 1

def playWord (x : DistQ n) (hx : Sized b x) (hn : n ≤ b) :
    Bill (playQ x) (playCost n b) := by
  let s := runE _ (sum_ok hx)
  have e : s.out = ∑ i, x i := by rw [s.exactOut,sumE,collected]; rfl
  exact if h : 0 < s.out.num then by
    have hp : 0 < ∑ i, x i := e ▸ Rat.num_pos.mp h
    let d := tab (f := fun i => x i / (∑ j, x j)) (k := price b (n+1)) fun i => by
      let a := runE (binary .div (.lit (x i)) (sumE x))
        (b := b) (k := n+1) ⟨⟨hx i,(sum_ok hx).1⟩,by
          rw [ops,ops,zero_add]; exact Nat.add_le_add_right (sum_ok hx).2 _⟩
      exact ⟨a.out,a.ticks,by rw [a.exactOut,Expr.value,eval,sumE,collected]; rfl,a.within⟩
    exact ⟨d.out,s.ticks+1+d.ticks,by rw [d.exactOut,playQ,ite_eq_left hp],
      (Nat.add_le_add (Nat.add_le_add_right s.within _) d.within).trans (Nat.le_add_right _ _)⟩
  else by
    have hp : ¬0 < ∑ i, x i := by rw [← e,← Rat.num_pos]; exact h
    let d := unif hn
    exact ⟨d.out,s.ticks+1+d.ticks,by rw [d.exactOut,playQ,ite_eq_right hp],
      Nat.add_le_add ((Nat.add_le_add_right s.within _).trans (Nat.le_add_right _ _)) d.within⟩

end GraphRegularity.Machine.WL
