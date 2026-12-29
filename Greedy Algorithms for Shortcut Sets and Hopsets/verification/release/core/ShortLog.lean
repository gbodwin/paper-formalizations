import MedMeter
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}


def logInit := put 9 1 >>ₛ put 10 0
def quickLog := logInit >>ₛ doFor 11 1 bk (fun _ => doubleStep)

theorem log_single (hk : 2 < k) (low : k ≤ c.n) (g : Header c m a k) (j : ℕ) (l : min (j+1) k ≤ register m 9) (b : register m 9 ≤ 2*k) :
    let t := act c doubleStep (setReg c m 11 j)
    Header c t a k ∧ min (j+1+1) k ≤ register t 9 ∧ register t 9 ≤ 2*k ∧
    (k ≤ j → register t 10=register m 10) := by
  have h := space c
  let v := setReg c m 11 j
  have r9 : register v 9 = register m 9 := get_other h (by decide) (by decide)
  have hd : Header c v a k := g.reg (by decide) (by decide) j
  refine ⟨hd.fixed _ (by decide) (by decide) (by decide),?_⟩
  rw [doubleStep,guard_act,test_lt,hd.2,readR (by decide) r9 (by unfold Fits;omega)]
  by_cases lt : register m 9 < k
  · rw [ite_eq_left lt,ite_eq_right Nat.one_ne_zero,seq_act,reg_fixed h (up 10) _ (by decide),
      put_act h (i:=9) (by decide),evalmul,readR (by decide) r9 (by unfold Fits;omega),
      show (2:E).eval c v=2 from rfl,h.fits (x:=2*register m 9) (by omega),
      set_get h (by decide) (by omega)]
    omega
  rw [ite_eq_right lt,ite_eq_left rfl,r9,get_other h (by decide) (by decide : 11 ≠ 10)]
  omega

theorem padded_eq (s : ℕ → Mem) (head : Header c (s 0) a k) (ini : register (s 0) 9=1)
    (hk : 2 < k) (low : k ≤ c.n) (step : ∀ j, s (j+1) = act c doubleStep (setReg c (s j) 11 j)) :
    register (s k) 10=register (s c.n) 10 := by
  have base (j : ℕ) : Header c (s j) a k ∧ min (j+1) k ≤ register (s j) 9 ∧ register (s j) 9 ≤ 2*k := by
    induction j with
    | zero => exact ⟨head,by omega,ini.le.trans (by omega)⟩
    | succ j ih =>
      rw [step]
      obtain ⟨a,b,e,_⟩ := log_single hk low ih.1 j ih.2.1 ih.2.2
      exact ⟨a,b,e⟩
  have eq (j : ℕ) (hj : k ≤ j) : register (s k) 10=register (s j) 10 := by
    induction j,hj using Nat.le_induction with
    | base => rfl
    | succ j le ih =>
      have q := base j
      rw [step]
      exact ih.trans ((log_single hk low q.1 j q.2.1 q.2.2).2.2.2 le).symm
  exact eq _ low

theorem unroll (c : Config) (u : Mem) (p : Cmd) (e : E) :
    act c (doFor 11 1 e (fun _ => p)) u = (times c 11 (p.run c) u (min (c.n+1) (e.eval c u))).1 := by
  simp only [act,doFor,Cmd.run,one_mul]

theorem step11 (c : Config) (u : Mem) (p : Cmd) (j : ℕ) :
    (times c 11 (p.run c) u (j+1)).1 = act c p (setReg c (times c 11 (p.run c) u j).1 11 j) := rfl

theorem log_pad (head : Header c u a k) (ini : register u 9 = 1)
    (hk : 2 < k) (low : k ≤ c.n) :
    register (act c (doFor 11 1 bk fun _ => doubleStep) u) 10 =
      register (act c (each 11 fun _ => doubleStep) u) 10 := by
  have h := space c
  let s := fun j => (times c 11 (doubleStep.run c) u j).1
  have step (j : ℕ) : s (j+1) = act c doubleStep (setReg c (s j) 11 j) := step11 c u doubleStep j
  rw [each,unroll,unroll,head.2,show N.eval c u = c.n from h.fits (x:=c.n) (by omega),
    Nat.min_eq_right (Nat.le_succ _),Nat.min_eq_right (by omega : k ≤ c.n+1)]
  exact padded_eq s head ini hk low step

/-- After k iterations the doubled word has reached k. Later iterations
of the old n-step loop could only have changed the index register. -/
theorem quick_log_exact (p : Header c m a k) (hk : 2 < k) (low : k ≤ c.n) :
    register (act c quickLog m) 10 = Nat.clog 2 k ∧ time c quickLog m ≤ 512+256*k := by
  have h := space c
  let u := act c logInit m
  have head := p.fixed logInit (by decide) (by decide) (by decide)
  have ini : register u 9 = 1 := by
    unfold u logInit;rw [seq_act,reg_fixed h _ _ (by decide),put_act h (by decide)]
    exact set_get h (by decide) (x:=1) (by omega)
  have pad := log_pad head ini hk low
  have orig := double_exact p hk low
  rw [logarithm,seq_act,seq_act] at orig
  rw [quickLog,seq_act,seq_cost]
  constructor
  · rw [pad,logInit,seq_act];exact orig
  have v := flat (k:=128) c logInit m (by decide) (by decide)
  have w := simple_loop (b:=256) 11 1 head.2.le (fun _ => doubleStep) (by decide) (by decide) (by decide)
  omega
end ShortcutRAM.Fast
