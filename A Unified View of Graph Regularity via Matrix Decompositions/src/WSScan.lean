import WSScore
open GraphRegularity GraphRegularity.PositiveSelector GraphRegularity.Machine GraphRegularity.Cost
open NotesBridge
namespace SelectorRun.WS
variable {n b k : ℕ} {A : QMat n}

def cmpTime (b : ℕ) := 10*(b+1)+7
def leW (b : ℕ) (x y : ℚ) := lessEq (b+1) (rep x) (rep y)

theorem cmp {x y : ℚ} (hx : Bits b (x:ℝ)) (hy : Bits b (y:ℝ)) :
    (leW b x y).1 = decide (x ≤ y) ∧ (leW b x y).2 ≤ cmpTime b :=
  compare_spec (fits_bits hx) (fits_bits hy)

def scanW (ha : LP.Input A b) (d : Fin n → ℕ) (init : Pair n) :
    List (Pair n) → Run (Pair n × ℚ)
  | [] =>
    let x := scoreW ha d init
    ((init,x.1.2),x.2)
  | C::cs =>
    let t := scanW ha d init cs
    let x := scoreW ha d C
    let y := leW (LP.scoreBits n b (W d)) x.1.2 t.1.2
    (if x.1.1 && !y.1 then (C,x.1.2) else t.1,t.2+(x.2+y.2+(n+3)))

def scanTime (n b w k : ℕ) :=
  scoreTime n b w+k*(scoreTime n b w+cmpTime (LP.scoreBits n b w)+(n+3))

theorem scan_spec (ha : LP.Input A b) (d : Fin n → ℕ) (init : Pair n) (cs : List (Pair n)) :
    let D := Search.scan (Search.num A) (costsQ d) init cs
    let t := scanW ha d init cs
    t.1 = (D,Search.key (Search.num A) (costsQ d) D) ∧ t.2 ≤ scanTime n b (W d) cs.length := by
  induction cs with
  | nil =>
    simp only [scanW,Search.scan,(score_spec ha d init).1,scanTime,List.length_nil,zero_mul,add_zero]
    exact ⟨trivial,(score_spec ha d init).2⟩
  | cons C cs ih =>
    obtain ⟨e,s⟩ := ih
    obtain ⟨eq,g⟩ := score_spec ha d C
    have a := cmp (LP.key_bits ha d C) (LP.key_bits ha d (Search.scan (Search.num A) (costsQ d) init cs))
    simp only [scanW,Search.scan,e,eq,scanTime,List.length_cons,Nat.succ_mul,← add_assoc]
    constructor
    · simp only [a.1,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,not_le]
      split <;> rfl
    · simp only [add_assoc] at *
      unfold scanTime at s
      have u := Nat.add_le_add s (Nat.add_le_add_right (Nat.add_le_add g a.2) (n+3))
      simpa only [add_assoc] using u

end SelectorRun.WS
