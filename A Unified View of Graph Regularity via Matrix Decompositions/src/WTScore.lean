import WTWords
open Finset
namespace GraphRegularity.WT
open Machine Cost DPTime
variable {V : Type} [Fintype V] [DecidableEq V] {n a : ℕ}
variable (e : Fin n ≃ V) (B : V × V → ℚ) (b : Bool)

def rawScore (S : Row n) :=
  collect fun i => collect fun j =>
    Expr.lit (if S[i] && !S[j] then B (e i,e j) else 0)
def score (S : Row n) :=
  let t := rawScore e B S
  if b then t else Expr.binary .minus (.lit 0) t

theorem score_eq (S : Finset V) :
    (score e B b (encode e S)).value = qScore B S b := by
  have h : (rawScore e B (encode e S)).value =
      ∑ p : V × V, if p.1 ∈ S ∧ p.2 ∉ S then B p else 0 := by
    simp only [rawScore,collected,Fintype.sum_prod_type]
    apply Fintype.sum_equiv e
    intro i
    apply Fintype.sum_equiv e
    intro j
    simp [Expr.value,encode]
  unfold score qScore
  cases b <;> simp [Expr.value,eval,h]

omit [Fintype V] [DecidableEq V] in
theorem score_size (h : ∀ p, Bits a (B p:ℝ)) (S : Row n) :
    Expr.Small a (score e B b S) ∧ (score e B b S).ops ≤ sOps n := by
  have z : Expr.Small a (rawScore e B S) ∧ (rawScore e B S).ops ≤ n*(n+1) := by
    unfold rawScore
    apply collectBudget (k := n)
    intro i
    simpa using collectBudget (k := 0) (b := a)
      (fun j => Expr.lit (if S[i] && !S[j] then B (e i,e j) else 0))
      (fun j => ⟨litSmall (h _) _,le_rfl⟩)
  have q : Expr.Small a (.lit 0) := by
    change Bits a ((0:ℚ):ℝ)
    rw [Rat.cast_zero]; exact Bits.zero
  unfold score
  dsimp only
  split
  · exact ⟨z.1,z.2.trans (Nat.le_succ _)⟩
  exact ⟨⟨q,z.1⟩,by rw [Expr.ops,Expr.ops,zero_add]; exact Nat.succ_le_succ z.2⟩

def better (a : ℕ) (X Y : Row n) : Timed Bool :=
  let x := Expr.run (fuel n a) (score e B b X)
  let y := Expr.run (fuel n a) (score e B b Y)
  let t := lessEq (fuel n a) x.1 y.1
  (t.1,x.2+y.2+t.2+40*sOps n)
def betterTime (n a : ℕ) := 2*(sOps n * scalarTime (fuel n a)) + (10*fuel n a+7) + 40*sOps n

variable (h : ∀ p, Bits a (B p:ℝ))
include h
theorem better_ok (X Y : Finset V) :
    (better e B b a (encode e X) (encode e Y)).1 = decide (qScore B X b ≤ qScore B Y b) ∧
    (better e B b a (encode e X) (encode e Y)).2 ≤ betterTime n a := by
  let u := Expr.width (kOps n + sOps n) a
  have ready (Z : Finset V) :
      let p := score e B b (encode e Z)
      (Expr.run (fuel n a) p).1 = rep (qScore B Z b) ∧
      (Expr.run (fuel n a) p).2 ≤ sOps n * scalarTime (fuel n a) ∧
      Machine.Fits (fuel n a) (rep (qScore B Z b)) := by
    intro p
    obtain ⟨sm,op⟩ := score_size e B b h (encode e Z)
    have h0 : Expr.width p.ops a ≤ u := by unfold u Expr.width p; gcongr; omega
    obtain ⟨v,t⟩ := Expr.run_ok sm h0
    rw [← score_eq e B b Z]
    exact ⟨v,t.trans (Nat.mul_le_mul_right _ op),fits_bits ((Expr.valBits sm).mono h0)⟩
  obtain ⟨x,tx,hx⟩ := ready X
  obtain ⟨y,ty,hy⟩ := ready Y
  obtain ⟨c,tc⟩ := compare_spec hx hy
  unfold better
  dsimp only
  rw [x,y]
  unfold betterTime
  rw [two_mul]
  exact ⟨c,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add tx ty) tc) _⟩

variable (ok : ℕ → Bool)
def chooseRow (a : ℕ) (ok : ℕ → Bool) (X Y : Row n) : Timed (Row n) :=
  let c := better e B b a X Y
  (if ok (count X) then if ok (count Y) then if c.1 then Y else X else X else Y,
    c.2+20*n+20)
def walk (a : ℕ) (ok : ℕ → Bool) : List (Row n) → Timed (Row n)
  | [] => (blank n,n+1)
  | X::L =>
    let t := walk a ok L
    let k := chooseRow e B b a ok X t.1
    (k.1,t.2+k.2)
def scanCharge (n a : ℕ) := betterTime n a + 20*n+20

theorem walk_ok (L : List (Finset V)) :
    (walk e B b a ok (L.map (encode e))).1 = encode e (TableRun.scan B ok b L).1 ∧
    (walk e B b a ok (L.map (encode e))).2 ≤ n+1+L.length*scanCharge n a := by
  induction L with
  | nil => simp [walk,blank_eq e,TableRun.scan]
  | cons X L ih =>
    let Y := (TableRun.scan B ok b L).1
    obtain ⟨c,tc⟩ := better_ok e B b h X Y
    rw [List.map_cons,walk,TableRun.scan]
    dsimp only
    rw [ih.1,chooseRow]
    dsimp only
    constructor
    · rw [count_eq,count_eq,c,TableRun.pick]
      simp only [decide_eq_true_eq,Y]
      split_ifs <;> rfl
    · rw [List.length_cons,Nat.succ_mul L.length,← add_assoc (n+1)]
      exact Nat.add_le_add ih.2 (Nat.add_le_add_right (Nat.add_le_add_right tc _) _)

end GraphRegularity.WT
