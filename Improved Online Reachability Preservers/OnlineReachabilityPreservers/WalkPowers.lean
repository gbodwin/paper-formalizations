import OnlineReachabilityPreservers.WalkAccount

/-! Apply the uniform all-size lower construction to the last pair.
The coordinates X,Y are any lower bounds in base-two logarithms. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BudgetWalk
open Real Comparison
variable {k s t : ℕ} {n p : ℕ → ℕ} {X Y : ℝ}

theorem powers (half : Bool) (two : 2 ≤ k) (ps : 0 < s)
    (hn : Schedule n) (hp : Schedule p)
    (vx : X*log 2 ≤ log (n t)) (py : Y*log 2 ≤ log (p t))
    (h : ℕ) (pos : 0 < h) :
    Y + Comparison.Box.gain X Y h ≤
      6+(t:ℝ)*(1+1/(s:ℝ))+(hits half k s n p t).card := by
  obtain ⟨B,full,d,_⟩ := full_exists (hn.pos t) (hp.pos t) k
  obtain ⟨paths,ss,free,e⟩ := full.1
  have ok : localOrderAdmissible half k paths := by
    cases half
    · exact free
    exact BridgeFree.halfFree free
  have b := (hn.pos _).trans_le d
  have a := account two ps hn hp t paths ss ok (show 0 < mass paths from e.symm ▸ b)
  change log (mass paths) ≤ _ at a
  rw [e] at a
  have low := Comparison.Box.log_bound (hn.pos t) (hp.pos t) full pos
  rw [Comparison.Box.gain_eq,log_mul (by norm_num) (by positivity),
    show (8:ℝ)=2^3 by norm_num,log_pow,Nat.cast_ofNat] at low
  rw [Comparison.Box.gain_eq]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < log 2)
  linarith only [a,low,mul_le_mul_of_nonneg_left vx
    (by positivity : (0:ℝ) ≤ 2/((h:ℝ)+2)),mul_le_mul_of_nonneg_left py
    (by positivity : (0:ℝ) ≤ (h:ℝ)/(h+1))]

/-- Leave space for the exact nonempty path budget. Losing a factor
of four in each input costs at most four bits in the estimate. -/
theorem scaled (half : Bool) (two : 2 ≤ k) (ps : 0 < s)
    (hn : Schedule n) (hp : Schedule p)
    (vx : X*log 2 ≤ log (n t)+2*log 2) (py : Y*log 2 ≤ log (p t)+2*log 2)
    (h : ℕ) (pos : 0 < h) :
    Y + Comparison.Box.gain X Y h ≤
      10+(t:ℝ)*(1+1/(s:ℝ))+(hits half k s n p t).card := by
  have z := powers (X:=X-2) (Y:=Y-2) (t:=t) half two ps hn hp
    (by linarith) (by linarith) h pos
  have l : 2/((h:ℝ)+2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have r : (h:ℝ)/(h+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [Comparison.Box.gain_eq] at z ⊢
  linarith only [z,l,r]

theorem first (half : Bool) (two : 2 ≤ k) (ps : 0 < s)
    (hn : Schedule n) (hp : Schedule p)
    (vx : X*log 2 ≤ log (n t)+2*log 2) (py : Y*log 2 ≤ log (p t)+2*log 2) :
    2/3*X + Y/2 ≤ 10+(t:ℝ)*(1+1/(s:ℝ))+(hits half k s n p t).card := by
  have a := scaled half two ps hn hp vx py 1 (by decide)
  rw [Comparison.Box.gain_eq,Nat.cast_one] at a
  linarith

theorem smooth (half : Bool) (two : 2 ≤ k) (ps : 0 < s)
    (hn : Schedule n) (hp : Schedule p)
    (vx : X*log 2 ≤ log (n t)+2*log 2) (py : Y*log 2 ≤ log (p t)+2*log 2) (xy : X ≤ Y) (lt : Y < 2*X) :
    Y + (2*X-Y)^2/(4*X+2*Y) ≤ 10+(t:ℝ)*(1+1/(s:ℝ))+(hits half k s n p t).card := by
  have opt := Comparison.Box.pick xy lt
  exact (add_le_add_right (opt.sharp xy lt).1 Y).trans (scaled half two ps hn hp vx py _ opt.1)

end OnlineReachabilityPreservers.BudgetWalk
