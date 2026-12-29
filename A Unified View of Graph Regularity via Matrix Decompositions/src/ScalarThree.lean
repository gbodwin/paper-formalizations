import ScalarRaw
namespace GraphRegularity.Gate.Raw
theorem triple (w a b c d : ℕ) (i j : Bool)
    (ha : a < 2^w) (hb : b < 2^w) (hc : c < 2^w) (hd : d < 2^w) :
    ∃ (s : Bool) (p r : Tape), p.length = 3*w+1 ∧ r.length = 3*w ∧
      Mag.signed s (val p) = Mag.signed i (a*d) + Mag.signed j (b*c) ∧ val r = c*d ∧
      Trace step (three w)
        (.first i j (code w a) (code w b) (code w d) (.flip (code w c) [] [])) (.done s p r) := by
  obtain ⟨r,lr,vr,tr⟩ := timesT w c d hc hd
  obtain ⟨u,lu,vu,tu⟩ := timesT w a d ha hd
  obtain ⟨v,lv,vv,tv⟩ := timesT w b c hb hc
  obtain ⟨s,p,lp,vp,tp⟩ := Mag.combine i j u v (lv.trans lu.symm)
  rw [lu] at lp tp
  rw [vu,vv] at vp
  have g := (Copy.clone (code w c)).lift (g := step)
    (.first i j (code w a) (code w b) (code w d)) (by intro x y h; simp only [step,h])
  have h := (Copy.clone (code w d)).lift (g := step)
    (.second i j (code w a) (code w b) (code w c) (code w c))
    (by intro x y h; simp only [step,h])
  rw [show (code w c).length = w by simp [code]] at g
  rw [show (code w d).length = w by simp [code]] at h
  have k := tr.lift (g := step) (.denom i j (code w a) (code w b) (code w c) (code w d))
    (by intro x y e; simp only [step,e])
  have l := tu.lift (g := step) (.left i j (code w b) (code w c) r)
    (by intro x y e; simp only [step,e])
  have m := tv.lift (g := step) (.right i j u r) (by intro x y e; simp only [step,e])
  have n := tp.lift (g := step) (.sum i j r) (by intro x y e; simp only [step,e])
  refine ⟨s,p,r,lp,lr,vp,vr,?_⟩
  exact g.trans (.cons rfl (h.trans (.cons rfl (k.trans (.cons rfl
    (l.trans (.cons rfl (m.trans (.cons rfl (n.trans (.cons rfl (.refl _))))))))))))

theorem magMul (x : ℤ) (y : ℕ) :
    Mag.signed (decide (x < 0)) (x.natAbs*y) = x*(y:ℤ) := by
  unfold Mag.signed
  rw [Int.natCast_mul]
  split
  · rename_i e
    rw [← neg_mul,show -(x.natAbs:ℤ) = x by simp at e; omega]
  · rename_i e
    rw [show (x.natAbs:ℤ) = x by simp at e; omega]
theorem xorMul (x y : ℤ) (k : ℕ) :
    Mag.signed (xor (decide (x < 0)) (decide (y < 0))) (x.natAbs*k) =
      Machine.negIf y (x*(k:ℤ)) := by
  rw [← magMul]
  by_cases e : y < 0 <;> by_cases h : x < 0 <;> simp [e,h,Machine.negIf,Mag.signed]
theorem magSub (x : ℤ) (k : ℕ) :
    Mag.signed (!decide (x < 0)) (x.natAbs*k) = -(x*(k:ℤ)) := by
  rw [← magMul]
  by_cases h : x < 0 <;> simp [h,Mag.signed]
end GraphRegularity.Gate.Raw
