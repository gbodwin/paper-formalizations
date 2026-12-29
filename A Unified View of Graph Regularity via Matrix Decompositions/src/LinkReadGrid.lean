import LinkRatio
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Model

def read : Box (ℕ × Store) (Store × ℕ) where
  S := Select.Count
  start x := .sum (.go [code] (fresh x.1) ⟨x.2,[],[]⟩ [])
  step := Select.count
  out
    | .done 4 m k => some (m,k+1)
    | _ => none
def readCost (W D : ℕ) := ticks W + (Key.per W+1+(W*(D+1)+1+1+1)+1)
theorem readT {p : Params} (h : Legal 4 w p.row) (t : ℕ) :
    let W := target 4 w t
    let m := Balanced.Buffer.buf W t p.row
    let d := 1+⌊p.ratio t⌋₊
    read.Runs (readCost W d) (4,m) (m,d) := by
  intro W m d
  obtain ⟨g,f⟩ := evaluate h t
  have a := f.lift (g:=Select.count) Select.Count.sum (by intro i t e;simp only [Select.count,e])
  have v := (Key.convert [p.ratio t] (w:=W) (by simpa using g) []).lift
    (g:=Select.count) (.div 4 m) (by intro i t e;simp only [Select.count,e])
  have ok := Key.small g
  simp only [List.length_singleton,one_mul,Key.packed,List.flatMap_singleton,List.append_nil] at v
  rw [show table W [p.ratio t] = record W (p.ratio t) by simp [table]] at v
  have l := (Select.convert ok).lift (g:=Select.count) (.parse 4 m) (by intro i t e;simp only [Select.count,e])
  rw [show d=⌊p.ratio t⌋₊+1 by unfold d;omega]
  exact ⟨Select.Count.done 4 m _,a.trans (.cons rfl ((Within.exactT v).trans
    (.cons rfl (l.trans (.one rfl))))),rfl,rfl⟩
end Model
end GraphRegularity.Gate.Trial.Handoff
