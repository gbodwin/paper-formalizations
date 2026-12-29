import AddrOffsets
namespace GraphRegularity.Gate.Addr
open Machine
variable {r : Bank} {e : Env} {n k l w : ℕ} {a b : Cmd} {x y : Expr}
def bin (o : Op) (a b : Cmd) := Cmd.op o ⋉ b ⋉ a
def binTime (k l : ℕ) := 1+(l+k+1)+1
theorem Builds.binT (o : Op) (h : Builds r e w a k x) (g : Builds r e w b l y) :
    Builds r e w (bin o a b) (binTime k l) (.binary o x y) := by
  intro s
  have p : Runs (.op o) 1 r e s r e (.inr o::s) := fun c => .one rfl
  rw [Program.code,List.append_assoc,List.append_assoc,List.singleton_append]
  exact p.seq ((g _).seq (h _))

def total (idx : Reg) (zero a : Cmd) := each idx (.op .plus) ⋉ zero ⋉ each idx a
def sumTime (n z k : ℕ) := eachTime n 1 + (z+eachTime n k+1)+1
def pluses (j : ℕ) (s : Program.Code) :=
  List.replicate j (Sum.inr Op.plus : Sum Symbol Op) ++ s
theorem opsT (idx : Reg) (hn : r .size = n) (hi : idx ≠ .size) (hz : r idx = 0)
    (s : Program.Code) :
    Runs (each idx (.op .plus)) (eachTime n 1) r e s r e (pluses n s) := by
  have z := eachT r idx (a := .op .plus) (k := 1) hn hi hz (fun _ => e)
    (fun j => pluses (n-j) s) (by
      intro j hj c
      rw [show n-j = (n-(j+1))+1 by omega,pluses,pluses,List.replicate_succ,List.cons_append]
      exact .one rfl)
  simpa [pluses] using z

def suffix (w : ℕ) (l : List Expr) (s : Program.Code) (j : ℕ) :=
  Program.code w (Expr.sum (l.drop j)) ++ pluses j s
theorem totalT (idx : Reg) (hn : r .size = n) (hi : idx ≠ .size) (hz : r idx = 0)
    (zero : Builds r e w b l (.lit 0)) (f : Fin n → Expr)
    (h : ∀ j : Fin n, Builds (put r idx j.val) e w a k (f j)) :
    Builds r e w (total idx b a) (sumTime n l k) (collect f) := by
  intro s
  let xs := (List.finRange n).map f
  have len : xs.length = n := by simp [xs]
  have t := eachT r idx (a := a) (k := k) hn hi hz (fun _ => e) (suffix w xs s) (by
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
  exact (opsT idx hn hi hz s).seq ((zero _).seq t)

theorem commit {b K : ℕ} (h : Builds r e (Expr.width K b+1) a k x)
    (hx : Expr.Small b x) (hk : x.ops ≤ K) :
    let w := Expr.width K b+1
    Runs (a ⋉ .save) (k+saveTime w K+1) r e [] r (store e (record w x.value)) [] := by
  intro w
  have u := h []
  rw [List.append_nil] at u
  exact u.seq (saveT _ _ hx hk)
end GraphRegularity.Gate.Addr
