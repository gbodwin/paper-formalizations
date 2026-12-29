import AddrBlock
namespace GraphRegularity.Gate.Addr
open Machine Occ.Word
variable {n w k : ℕ} {r : Bank} {e : Env} {P : Occ.Part (Fin n)} {d : Data n}
def masked (a : Cmd) := choose .i .p (choose .j .q a zero) zero
def maskTime (n k : ℕ) := chooseTime n (chooseTime n k)
theorem maskT {a : Cmd} {x : Expr} {i j : Fin n} {p : Fin n × Fin n}
    (h : Ready n r) (hg : e.grid = eqGrid P) (hm : e.mem = table w (cells d))
    (f : Ref r .i i) (g : Ref r .j j) (hp : r .p = p.1.val) (hq : r .q = p.2.val)
    (hk : cap n w ≤ k) (ha : Builds r e w a k x) :
    Builds r e w (masked a) (maskTime n k)
      (if inBlock P p (i,j) then x else .lit 0) := by
  have u := chooseT h hg g (j := p.2) (v := .q) ⟨hq,by decide,by decide⟩ ha
    ((zeroT h hm).mono hk)
  have v := chooseT h hg f (j := p.1) (v := .p) ⟨hp,by decide,by decide⟩ u
    ((zeroT h hm).mono (hk.trans (by unfold chooseTime; dsimp; omega)))
  simpa only [masked,maskTime,inBlock,Bool.and_eq_true,decide_eq_true_eq,ite_and] using v

def numerator := total .i zero (total .j zero (masked (getM .i .j)))
def weight (u v : Reg) := bin .mul (getV 0 u) (getV 0 v)
def denominator := total .i zero (total .j zero (masked (weight .i .j)))
def sums (n w k : ℕ) := sumTime n (cap n w) (sumTime n (cap n w) (maskTime n k))
def wt (n w : ℕ) := binTime (cap n w) (cap n w)
def residual := bin .minus (getM .p .q)
  (bin .mul (weight .p .q) (bin .div numerator denominator))
def resTime (n w : ℕ) := binTime (cap n w)
  (binTime (wt n w) (binTime (sums n w (cap n w)) (sums n w (wt n w))))

theorem wtT {u v : Reg} {i j : Fin n} (h : Ready n r) (hm : e.mem = table w (cells d))
    (a : Ref r u i) (b : Ref r v j) :
    Builds r e w (weight u v) (wt n w) (.binary .mul (.lit (d.u i)) (.lit (d.u j))) :=
  Builds.binT .mul (vectorT h hm (v := d.u) (t := 0) rfl (by decide) a)
    (vectorT h hm (v := d.u) (t := 0) rfl (by decide) b)

theorem residualT (h : Loop n r) (hg : e.grid = eqGrid P) (hm : e.mem = table w (cells d))
    (p : Fin n × Fin n) (hp : r .p = p.1.val) (hq : r .q = p.2.val) :
    Builds r e w residual (resTime n w) (residualE P d.M d.u p) := by
  have a : Builds r e w numerator (sums n w (cap n w)) (numE P d.M p) := by
    apply doubleT h hm
    intro t i j ht u v m
    have z := maskT ht hg hm u v (p := p) ((m .p (by decide) (by decide)).trans hp)
      ((m .q (by decide) (by decide)).trans hq) le_rfl (matrixT ht hm u v)
    split <;> rename_i hh <;> simpa only [hh,Bool.false_eq_true,↓reduceIte] using z
  have b : Builds r e w denominator (sums n w (wt n w)) (denE P d.u p) := by
    apply doubleT h hm
    intro t i j ht u v m
    exact maskT ht hg hm u v (p := p) ((m .p (by decide) (by decide)).trans hp)
      ((m .q (by decide) (by decide)).trans hq) (by unfold wt binTime; omega) (wtT ht hm u v)
  have u : Ref r .p p.1 := ⟨hp,by decide,by decide⟩
  have v : Ref r .q p.2 := ⟨hq,by decide,by decide⟩
  exact Builds.binT .minus (matrixT h.toReady hm u v)
    (Builds.binT .mul (wtT h.toReady hm u v) (a.binT .div b))
end GraphRegularity.Gate.Addr
