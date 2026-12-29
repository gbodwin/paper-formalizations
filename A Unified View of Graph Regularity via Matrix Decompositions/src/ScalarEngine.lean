import ScalarProgram
namespace GraphRegularity.Gate.Program
open Machine

def sign (v : ℚ) : Symbol := .inl (decide (v.num < 0))
theorem popT (s : Code) (d : Store) (op : Op) (x y : ℚ) (w : ℕ) :
    Trace step (1+w+1+w+1) (.next (.inr op::s) (record w y ++ (record w x ++ d)))
      (.run s d (Scalar.start w op (word w x) (word w y))) := by
  have a := rightT s op w y.num.natAbs y.den (sign y::(record w x ++ d)) [] []
  have b := leftT s op (word w y) w x.num.natAbs x.den 0 (sign x::d) [] []
  simp only [List.append_nil,zero_add] at a b
  rw [show record w x ++ d = digits w x.num.natAbs x.den ++ sign x::d by simp [record,sign]] at a
  rw [show record w y ++ (record w x ++ d) =
    digits w y.num.natAbs y.den ++ sign y::(digits w x.num.natAbs x.den ++ sign x::d)
      by simp [record,sign]]
  rw [show 1+w+1+w+1 = w+(w+1+1)+1 by omega]
  exact .cons rfl (a.trans (.cons rfl (b.trans (.cons rfl (.refl _)))))

theorem emitT (s : Code) (d : Store) (x : ℚ) (w : ℕ) :
    Trace step (w+1+1) (.run s d (.done (word w x))) (.next s (record w x ++ d)) := by
  have h := writeT s w x.num.natAbs x.den (sign x::d) [] []
  simp only [List.append_nil] at h
  rw [show record w x ++ d = digits w x.num.natAbs x.den ++ sign x::d by simp [record,sign]]
  exact .cons rfl (h.trans (.cons rfl (.refl _)))

def perOp (w : ℕ) := 1+w+1+w+1+Scalar.time w+(w+1+1)
theorem operation (s : Code) (d : Store) (op : Op) (w : ℕ) (x y : ℚ)
    (hx : Fits w (rep x)) (hy : Fits w (rep y)) (hz : Fits w (rep (eval op x y))) :
    Within step (perOp w) (.next (.inr op::s) (record w y ++ (record w x ++ d)))
      (.next s (record w (eval op x y) ++ d)) := by
  have t := (Scalar.operate op hx hy hz).lift (g := step) (.run s d)
    (by intro i j e; simp only [step,e])
  exact ((Within.exactT (popT _ _ _ _ _ _)).trans t).trans (.exactT (emitT _ _ _ _))

def bill (w k : ℕ) := (k+1)*(w+1)+k*perOp w
theorem bill_eq (w a b : ℕ) : bill w (a+b+1) = bill w a + bill w b + perOp w := by
  unfold bill; ring

theorem execute {b k : ℕ} {e : Expr} (h : Expr.Small b e) (hk : e.ops ≤ k) (s : Code) (d : Store) :
    let w := Expr.width k b + 1
    Within step (bill w e.ops) (.next (code w e ++ s) d) (.next s (record w e.value ++ d)) := by
  intro w
  have fits (a : Expr) (ha : Expr.Small b a) (he : a.ops ≤ k) : Fits w (rep a.value) :=
    fits_bits ((Expr.valBits ha).mono (by unfold Expr.width; gcongr))
  induction e generalizing s d with
  | lit x =>
    have t := pushT s (record w x).reverse d
    rw [List.reverse_reverse,List.length_reverse,record] at t
    simpa [bill,Expr.ops,code,Expr.value,record] using Within.exactT t
  | binary op a c ia ic =>
    have he := fits _ h hk
    rw [Expr.ops] at hk
    have ha : a.ops ≤ k := by omega
    have hc : c.ops ≤ k := by omega
    have x := ia h.1 ha (code w c ++ (.inr op::s)) d
    have y := ic h.2 hc (.inr op::s) (record w a.value ++ d)
    have z := operation s d op w _ _ (fits _ h.1 ha) (fits _ h.2 hc) he
    rw [Expr.ops,bill_eq,code,List.append_assoc,List.append_assoc,List.singleton_append]
    exact (x.trans y).trans z
end GraphRegularity.Gate.Program
