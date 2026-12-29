import SelectTotal
namespace GraphRegularity.Gate.Select
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b s : ℕ} {A : QMat n} {d : Fin n → ℕ} {F : Pack.Port} {L : DenseOptimizer n}
inductive Count where
  | sum (u : S)
  | div (n : ℕ) (m : Store) (u : Key.Div)
  | parse (n : ℕ) (m : Store) (u : Horner)
  | done (n : ℕ) (m : Store) (v : ℕ)
def count : Count → Option Count
  | .sum u =>
    match Addr.step u with
    | some v => some (.sum v)
    | none => match u with
      | .go [] t ⟨m,[],x⟩ [] => some (.div (t .size) m (.next x []))
      | _ => none
  | .div n m u =>
    match Key.step u with
    | some v => some (.div n m v)
    | none => match u with
      | .done a => some (.parse n m (.read a 0))
      | _ => none
  | .parse n m u =>
    match Select.parse u with
    | some v => some (.parse n m v)
    | none => match u with
      | .done a => some (.done n m a)
      | _ => none
  | _ => none
def cost (n w u : ℕ) := totalCost n w+(Key.per w+1+(w*(u+1+1)+1+1+1)+1)
theorem countT (b : ℕ) (A : QMat n) (d : Fin n → ℕ) :
    let w := precision n b (W d)
    let m := Pack.mem A d w
    Within count (cost n w (W d)) (.sum (state n m)) (.done n m (W d)) := by
  intro w m
  obtain ⟨g,h⟩ := totalT b A d
  have a := h.lift (g:=count) Count.sum (by intro i j e;simp only [count,e])
  have v := (Key.convert [(W d:ℚ)] (w:=w) (by simpa using g) []).lift (g:=count) (.div n m)
    (by intro i j e;simp only [count,e])
  have ok := Key.small g
  simp only [List.length_singleton,one_mul,Key.packed,List.flatMap_singleton,List.append_nil,
    Nat.floor_natCast] at v ok
  rw [show table w [(W d:ℚ)] = record w (W d) by simp [table]] at v
  have l := (convert ok).lift (g:=count) (.parse n m) (by intro i j e;simp only [count,e])
  exact a.trans (.cons rfl ((Within.exactT v).trans (.cons rfl (l.trans (.one rfl)))))
end GraphRegularity.Gate.Select
