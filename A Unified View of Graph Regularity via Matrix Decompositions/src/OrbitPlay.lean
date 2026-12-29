import OrbitScale
namespace GraphRegularity.Gate.Orbit.Play
open Machine Addr Cost
variable {n w j b : ℕ} {P : ℚ} {x : DistQ n} {e : Env} {r : Bank}
def norm (x : DistQ n) (i : Fin n) :=
  let s := WL.sumE x
  Expr.binary .plus (.binary .div (.lit (x i)) s)
    (.binary .div (.binary .minus (.lit 1) (.binary .div s s)) (.lit n))
theorem exactPlay (hx : ∀ i, 0 ≤ x i) (i : Fin n) : (norm x i).value = playQ x i := by
  simp only [norm,WL.sumE,Expr.value,eval,collected,playQ]
  have h : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ => hx j
  rcases h.eq_or_lt with h|h
  · simp [← h,uniform]
  · simp [h,div_self h.ne']
theorem ok (hn : n ≤ b) (hx : WL.Sized b x) (i : Fin n) : WL.Valid b (adjOps n) (norm x i) := by
  have t := WL.sum_ok hx
  refine ⟨⟨⟨hx i,t.1⟩,⟨WL.oneBit,t.1,t.1⟩,WL.natBit hn⟩,?_⟩
  have le := t.2
  simp only [norm,Expr.ops,adjOps,pairOps]
  omega
def mass := Addr.total .j (read 0) (get .j)
def massTime (n w : ℕ) := sumTime n (cost w 0) (grab n w)
def point := bin .plus (bin .div (get .i) mass)
  (bin .div (bin .minus (read 1) (bin .div mass mass)) (read 2))
def per (n w : ℕ) :=
  let k := massTime n w
  binTime (binTime (grab n w) k) (binTime (binTime (cost w 1) (binTime k k)) (cost w 2))
theorem pointT (h : Ready n r) (hz : r .j = 0) (hm : e.mem = input w j P x)
    {i : Fin n} (hi : Ref r .i i) : Builds r e w point (per n w) (norm x i) := by
  have a := getT h hm hi
  have t : Builds r e w mass (massTime n w) (WL.sumE x) := by
    apply totalT .j h.hn (by decide) hz (readT h (xs:=fields n j P ++ Addr.row x) hm (i:=0) rfl)
    intro k
    exact getT (i:=k) (z:=.j) (h.set .j k.val (by decide) (by decide) (by decide)) hm
      ⟨rfl,by decide,by decide⟩
  unfold input at hm
  exact Builds.binT .plus (Builds.binT .div a t)
    (Builds.binT .div (Builds.binT .minus (readT h hm (i:=1) rfl) (Builds.binT .div t t))
      (readT h hm (i:=2) rfl))
def program := each .i (point ⋉ .save)
def time (n w : ℕ) := eachTime n (per n w+saveTime w (adjOps n)+1)
theorem execute (hn : n ≤ b) (hx : WL.Sized b x) (hz : ∀ i, 0 ≤ x i)
    (hm : e.mem = input (precision n b) j P x) :
    let w := precision n b
    Runs program (time n w) (fresh n) e [] (fresh n) (store e (vcode w (playQ x))) [] := by
  intro w
  rw [vcode_eq]
  unfold program time
  apply batch (n:=n) (r:=fresh n) .i rfl (by decide) rfl
  intro i t
  have h := (loopReady n).toReady.set .i i.val (by decide) (by decide) (by decide)
  have a := pointT (i:=i) (e:=store e t) h rfl hm ⟨rfl,by decide,by decide⟩
  rw [← exactPlay hz]
  exact commit a (ok hn hx i).1 (ok hn hx i).2
end GraphRegularity.Gate.Orbit.Play
