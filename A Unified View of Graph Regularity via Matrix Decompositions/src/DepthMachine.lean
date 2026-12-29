import DepthCount
import DepthBound
namespace GraphRegularity.Gate.Depth.Schedule
inductive State where
  | eval (n : ℕ) (s : Depth.State)
  | unary (m : Store) (s : Unary.State)
  | done (m : Store) (k : ℕ)
def step : State → Option State
  | .eval n s =>
    match Depth.step s with
    | some t => some (.eval n t)
    | none => match s with
      | .done m x => some (.unary m (.init n 4 x))
      | _ => none
  | .unary m s =>
    match Unary.step s with
    | some t => some (.unary m t)
    | none => match s with
      | .done k => some (.done m k)
      | _ => none
  | _ => none
def cost (n b : ℕ) := Depth.cost b+(Unary.cost n (width b)+1)+1
def rounds (ε : ℚ) := Occ.depth true ε (Occ.count ε)
theorem compute (n : ℕ) {ε : ℚ} {b : ℕ} (he : Cost.Bits b (ε:ℝ)) :
    let m := table (width b) [1,ε]
    Within step (cost n b) (.eval n (Depth.start m)) (.done m (min n (rounds ε))) := by
  intro m
  obtain ⟨le,t⟩ := Depth.count he
  have a := t.lift (g := step) (.eval n) (by intro x y u; simp only [step,u])
  have c := (Unary.run n _ _ le).lift (g := step) (.unary m)
    (by intro x y u; simp only [step,u])
  have eq : rounds ε = (Occ.count ε - 4)/5 := by simp [rounds,Occ.depth,Occ.count]
  rw [eq]
  exact (a.trans (.cons rfl c)).trans (.one rfl)

theorem cap_eq {n : ℕ} [NeZero n] (q : Machine.OracleQ n) (U : ℕ) (A : Machine.MatrixQ n)
    (η ε : ℚ) :
    Occ.generate (Equiv.refl _) q U A true η (min n (rounds ε)) =
      Occ.generate (Equiv.refl _) q U A true η (rounds ε) := by
  have h := Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases hk : rounds ε < n
  · rw [min_eq_right hk.le]
  · rw [min_eq_left (le_of_not_gt hk)]
    simp [Occ.generate,h,show 0 < rounds ε by omega,hk]
end GraphRegularity.Gate.Depth.Schedule
