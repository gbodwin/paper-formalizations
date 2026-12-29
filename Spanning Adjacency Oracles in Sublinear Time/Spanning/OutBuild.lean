import Spanning.OutJoin

namespace Spanning.Out
open State
variable {n : ℕ} {s : State (Vertex n)} {q : Table n}

def walk (q : Table n) : List (Edge n) → Memory.CPU.Task (Table n)
| [] => ⟨q,1⟩
| e::es =>
  let z := updateTable q e
  let a := walk z.val es
  ⟨a.val,z.steps+a.steps+6⟩

theorem walk_ok (ok : Agrees q s) (es : List (Edge n)) :
    let out := walk q es
    Agrees out.val (sweep s es) ∧
      energy s*40+out.steps ≤ energy (sweep s es)*40+es.length*(stepPrice n+6)+1 := by
  induction es generalizing q s with
  | nil => exact ⟨ok,by simp [walk,sweep]⟩
  | cons e es ih =>
    obtain ⟨a,b⟩ := update_ok ok e
    obtain ⟨c,d⟩ := ih a
    refine ⟨c,?_⟩
    simp only [walk,sweep,List.length_cons,Nat.succ_mul]
    unfold advance at b d
    omega

def build (es : List (Edge n)) : Memory.CPU.Task (Table n) :=
  let q := walk (fresh n) es
  ⟨q.val,16*n+4+q.steps⟩

def buildCost (n d : ℕ) :=
  16*n+5+n*Nat.clog 2 n*40+d*(stepPrice n+6)

theorem build_ok (es : List (Edge n)) {d : ℕ} (le : es.length ≤ d) :
    Agrees (build es).val (sweep start es) ∧ (build es).steps ≤ buildCost n d := by
  obtain ⟨a,b⟩ := walk_ok (fresh_ok n) es
  refine ⟨a,?_⟩
  have c := Nat.mul_le_mul_right 40 (energy_limit (sweep start es))
  have t := Nat.mul_le_mul_right (stepPrice n+6) le
  simp only [build,buildCost]
  omega

end Spanning.Out
