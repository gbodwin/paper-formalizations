import PackBlock
namespace GraphRegularity.Gate.Pack
open Addr Machine
def repeatQ (x : Reg) (a : Cmd) := Cmd.add .q x ⋉ .loop x a
def copies (idx : Reg) (zero a : Cmd) := repeatQ idx (.op .plus) ⋉ zero ⋉ repeatQ idx a
variable (r : Bank) (x : Reg)
theorem repeatT {a : Cmd} {k n : ℕ} (hn : r .q = n) (hx : x ≠ .q) (hz : r x = 0)
    (f : ℕ → Env) (v : ℕ → Program.Code)
    (h : ∀ j < n, Runs a k (put r x j) (f (j+1)) (v (j+1)) (put r x j) (f j) (v j)) :
    Runs (repeatQ x a) (eachTime n k) r (f n) (v n) r (f 0) (v 0) := by
  have p := copyT r (f n) (v n) .q x hx.symm
  rw [hn,hz,zero_add] at p
  have q := loopT r x n f v h
  rw [show put r x 0 = r by rw [← hz]; exact Function.update_eq_self _ _] at q
  exact p.seq q
variable {r : Bank} {n k l w : ℕ} {e : Env} {a b : Cmd}
theorem opsQ (idx : Reg) (hn : r .q = n) (hi : idx ≠ .q) (hz : r idx = 0)
    (s : Program.Code) :
    Runs (repeatQ idx (.op .plus)) (eachTime n 1) r e s r e (pluses n s) := by
  have z := repeatT r idx (a := .op .plus) (k := 1) hn hi hz (fun _ => e)
    (fun j => pluses (n-j) s) (by
      intro j hj c
      rw [show n-j = (n-(j+1))+1 by omega,pluses,pluses,List.replicate_succ,List.cons_append]
      exact .one rfl)
  simpa [pluses] using z

theorem totalQ (idx : Reg) (hn : r .q = n) (hi : idx ≠ .q) (hz : r idx = 0)
    (zero : Builds r e w b l (.lit 0)) (f : Fin n → Expr)
    (h : ∀ j : Fin n, Builds (put r idx j.val) e w a k (f j)) :
    Builds r e w (copies idx b a) (sumTime n l k) (collect f) := by
  intro s
  let xs := (List.finRange n).map f
  have len : xs.length = n := by simp [xs]
  have t := repeatT r idx (a := a) (k := k) hn hi hz (fun _ => e) (suffix w xs s) (by
    intro j hj
    have hd : j < xs.length := by omega
    have q := h ⟨j,hj⟩ (suffix w xs s (j+1))
    have eq : xs[j] = f ⟨j,hj⟩ := by simp [xs]
    rw [← eq] at q
    unfold suffix at q ⊢
    rw [← List.getElem_cons_drop hd,Expr.sum,Program.code,List.append_assoc,
      List.append_assoc,List.singleton_append]
    simpa only [pluses,List.replicate_succ,List.cons_append] using q)
  have u : suffix w xs s n = Program.code w (.lit 0) ++ pluses n s := by
    rw [suffix,List.drop_eq_nil_of_le len.le,Expr.sum]
  have v : suffix w xs s 0 = Program.code w (collect f) ++ s := by
    simp [suffix,pluses,collect,xs]
  rw [u,v] at t
  exact (opsQ idx hn hi hz s).seq ((zero _).seq t)

end GraphRegularity.Gate.Pack
