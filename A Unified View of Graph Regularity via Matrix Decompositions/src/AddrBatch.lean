import AddrPivot
import AddrResidual
namespace GraphRegularity.Gate.Addr
open Machine
variable {n k : ℕ} {r : Bank} {a : Cmd} {e : Env}
def pieces (f : Fin n → Store) := (List.finRange n).map f
theorem batch (idx : Reg) (hn : r .size = n) (hi : idx ≠ .size) (hz : r idx = 0)
    (f : Fin n → Store)
    (h : ∀ (j : Fin n) (d : Store), Runs a k (put r idx j.val) (store e d) []
      (put r idx j.val) (store (store e d) (f j)) []) :
    Runs (each idx a) (eachTime n k) r e [] r (store e (pieces f).flatten) [] := by
  let xs := pieces f
  have len : xs.length = n := by simp [xs,pieces]
  have t := eachT r idx (a := a) (k := k) hn hi hz
    (fun j => store e (xs.drop j).flatten) (fun _ => []) (by
      intro j hj
      have hd : j < xs.length := by omega
      have q := h ⟨j,hj⟩ (xs.drop (j+1)).flatten
      have eq : xs[j] = f ⟨j,hj⟩ := by simp [xs,pieces]
      rw [← eq] at q
      rw [← List.getElem_cons_drop hd,List.flatten_cons]
      simpa only [store,List.append_assoc] using q)
  rw [List.drop_eq_nil_of_le len.le,List.drop_zero] at t
  exact t

def fresh (n : ℕ) : Bank := fun z => if z = .size then n else 0
def vcode (w : ℕ) (v : DistQ n) := table w (row v)
def mcode (w : ℕ) (m : MatrixQ n) :=
  (pieces (fun i => vcode w (fun j => m (i,j)))).flatten
theorem vcode_eq (w : ℕ) (v : DistQ n) :
    vcode w v = (pieces fun i => record w (v i)).flatten := by
  simp [vcode,table,row,pieces,List.flatMap_def,Function.comp_def]
theorem loopReady (n : ℕ) : Loop n (fresh n) := ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩
theorem Loop.set (h : Loop n r) (z : Reg) (m : ℕ) (u : z = .p ∨ z = .q) :
    Loop n (put r z m) := by
  rcases u with rfl|rfl <;>
    exact ⟨h.toReady.set _ m (by decide) (by decide) (by decide),
      by simp [put,h.hi],by simp [put,h.hj]⟩
end GraphRegularity.Gate.Addr
