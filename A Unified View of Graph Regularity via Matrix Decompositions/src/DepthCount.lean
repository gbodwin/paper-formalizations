import AdaptiveMachine
import KeyFloor
namespace GraphRegularity.Gate.Depth
open Machine Addr Occ.Word
def memory (w : ℕ) (ε : ℚ) : Env := ⟨table w [1,ε],[],[]⟩
def read := Cmd.bump ⋉ .load
def program := bin .div .load (bin .mul read read) ⋉ .save
def width (b : ℕ) := Expr.width 2 b+1
def price (b : ℕ) :=
  let w := width b
  let k := 1+readTime w 1+1
  binTime (readTime w 0) (binTime k k)+saveTime w 2+1
theorem generate {b : ℕ} {ε : ℚ} (he : Cost.Bits b (ε:ℝ)) :
    let w := width b
    let e := memory w ε
    Runs program (price b) (fresh 0) e [] (fresh 0)
      (store e (record w (countExpr ε).value)) [] := by
  intro w e
  have a : Builds (fresh 0) e w .load (readTime w 0) (.lit 1) := by
    intro s
    have t := Addr.loadT (fresh 0) e s (w := w) (i := 0) rfl (l := [1,ε]) rfl (by simp)
    rw [show put (fresh 0) .ptr 0 = fresh 0 from Function.update_eq_self _ _] at t
    exact t
  have g : Builds (fresh 0) e w read (1+readTime w 1+1) (.lit ε) :=
    literal rfl (xs := [1,ε]) rfl (bump (fresh 0)) (by simp)
  have t := Builds.binT .div a (Builds.binT .mul g g)
  exact commit t (countValid he).1 (countValid he).2

inductive State where
  | run (s : S)
  | divide (m : Store) (p : Key.Div)
  | done (m : Store) (x : Tape)
def step : State → Option State
  | .run s =>
    match Addr.step s with
    | some t => some (.run t)
    | none => match s with
      | .go [] _ ⟨m,[],d⟩ [] => some (.divide m (.next d []))
      | _ => none
  | .divide m p =>
    match Key.step p with
    | some t => some (.divide m t)
    | none => match p with
      | .done x => some (.done m x)
      | _ => none
  | _ => none
def start (m : Store) := State.run (.go [program] (fresh 0) ⟨m,[],[]⟩ [])
def cost (b : ℕ) := price b+(Key.per (width b)+1+1)+1
theorem count {b : ℕ} {ε : ℚ} (he : Cost.Bits b (ε:ℝ)) :
    let w := width b
    let m := table w [1,ε]
    Occ.count ε < 2^w ∧ Within step (cost b) (start m) (.done m (bits w (Occ.count ε)).reverse) := by
  intro w m
  let v := (countExpr ε).value
  have h : Key.Good w v := by
    refine ⟨fits_bits (Expr.valBits (countValid he).1),?_⟩
    change 0 ≤ 1/(ε*ε)
    exact div_nonneg zero_le_one (mul_self_nonneg _)
  have a := ((generate he) []).lift (g := step) State.run
    (by intro i j g; simp only [step,g])
  rw [show store (memory w ε) (record w v) = ⟨m,[],record w v⟩ by simp [store,memory,m]] at a
  have u := (Key.convert [v] (w := w) (by simpa using h) []).lift
    (g := step) (.divide m) (by intro i j g; simp only [step,g])
  simp only [List.length_singleton,one_mul,Key.packed,List.flatMap_singleton,List.append_nil,
    show ⌊v⌋₊ = Occ.count ε from countEq ε] at u
  rw [show table w [v] = record w v by simp [table]] at u
  exact ⟨(countEq ε) ▸ Key.small h,(a.trans (.cons rfl (.exactT u))).trans (.one rfl)⟩
end GraphRegularity.Gate.Depth
