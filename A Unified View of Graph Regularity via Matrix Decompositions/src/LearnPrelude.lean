import LearnInspect
namespace GraphRegularity.Gate.LearnRun.Pass
open Machine Addr Orbit Cost
variable {n j b k : ℕ} {x : DistQ n} {M : MatrixQ n} {P : ℚ}
def level (n b : ℕ) := Expr.width 4 b + WL.testBits n b
def capacity (n b : ℕ) := level n b + stored n (level n b) (level n b)
def width (n b : ℕ) := precision n (capacity n b)
theorem reserve (n b : ℕ) : b ≤ capacity n b :=
  (show b ≤ Expr.width 4 b from Nat.le_add_left _ _).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
theorem positive (hx : WL.Scores k x) : ∀ i, 0 ≤ x i := by
  intro i
  obtain ⟨r,_,e⟩ := hx i
  rw [e];positivity
theorem played (hx : WL.Scores k x) : ∀ i, 0 ≤ playQ x i := by
  intro i
  unfold playQ
  split
  · exact div_nonneg (positive hx i) (by positivity)
  · unfold uniform;positivity
def beginWith (n : ℕ) (m h x : Store) := State.seed n m (.flip h [] x)
def reached (w j : ℕ) (P : ℚ) (x : DistQ n) (m : Store) (v : Option (VecQ n)) :=
  let p := playQ x
  State.inspect (header w n j P) (Orbit.input w j P x) (vcode w p)
    (.done n (Orbit.input w j P p) m (v.map (vector w)))
def price (n b : ℕ) :=
  let w := width n b
  let H := Copy.time (Feed.hlen w)
  H+(Play.time n w+(Copy.time (Feed.size n w)+(H+(Check.time n (level n b)+1)+1)+1)+1)
theorem inspect (hn : n ≤ b) (hj : j ≤ b) (hm : WL.Sized b M) (hP : Bits b (P:ℝ))
    (hx : WL.Scores k x) (hk : k ≤ b) (hp : WL.Sized b (playQ x)) :
    let w := width n b
    let m := mcode w M
    Within step (price n b) (beginWith n m (header w n j P) (vcode w x))
      (reached w j P x m (testQ (order n) M P j (playQ x)).1) := by
  intro w m
  let h := header w n j P
  let u := Orbit.input w j P x
  let p := vcode w (playQ x)
  have a := (Copy.both h (vcode w x)).lift (g:=step) (.seed n m)
    (by intro i y e;simp only [step,e])
  have l := reserve n b
  have c := (Play.execute (hn.trans l) (hx.bits (hk.trans l)) (positive hx)
    (e:=⟨u,[],[]⟩) (j:=j) (P:=P) rfl []).lift (g:=step) (.play m h)
      (by intro i y e;simp only [step,e])
  have f := (Copy.clone p).lift (g:=step) (.clone n m h u) (by intro i y e;simp only [step,e])
  have t := (Copy.both h p).lift (g:=step) (.prepend n m u p) (by intro i y e;simp only [step,e])
  have v := (Check.run hm hn hj hp hP (d:=level n b) (Nat.le_add_right _ _)).lift
    (g:=step) (.inspect h u p) (by intro i y e;simp only [step,e])
  rw [show h.length = Feed.hlen w from lenH _ _ _ _,show h ++ vcode w x=u from (input_eq w j P x).symm] at a
  simp only [store,List.append_nil] at c
  rw [show p.length = Feed.size n w from lenX _ _] at f
  rw [show h.length = Feed.hlen w from lenH _ _ _ _,
    show h ++ p=Orbit.input w j P (playQ x) from (input_eq _ _ _ _).symm] at t
  exact (Within.exactT a).trans (.cons rfl (c.trans (.cons rfl
    ((Within.exactT f).trans (.cons rfl ((Within.exactT t).trans (.cons rfl v)))))))
end GraphRegularity.Gate.LearnRun.Pass
