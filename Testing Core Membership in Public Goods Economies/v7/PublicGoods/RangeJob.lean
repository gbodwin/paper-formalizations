import PublicGoods.LPReduction
set_option autoImplicit false
namespace PublicGoods.Exact.Bits
variable {n k b : ℕ} {D : Data n k} {a : QV n}

def rangeJob (D : Data n k) (i : Fin n) := unitJob (rows D 1 [i])

theorem range_cost (hi : Input b D a) (i : Fin n) :
    Budgeted (rangeJob D i) (k+1) (b+1) := by
  have hlen : (rows D 1 [i]).length = k+1 := by simp [rows_length]
  refine ⟨unit_legal (by intro e; simp [e] at hlen),?_,by simpa [rangeJob,unitJob] using hlen.le⟩
  simp only [light,rangeJob,unitJob,rows,List.forall_mem_map,Prod.forall]
  intro j l _
  exact ⟨Small.one _,((hi.1 j l).1.sub (Small.one 0)),fun t =>
    ((hi.1 j l).2 t).mono (Nat.le_succ _)⟩

theorem range_reply (D : Data n k) (i : Fin n) (u : Ticket (rangeJob D i))
    (h : Verify _ u) : u.z ≤ 0 ↔ (upper D i).value ≤ 0 := by
  rw [upper_iff]
  constructor
  · intro hz x hx
    have h1 := optimal h (y := x) (v := pay D x i - 1)
      ((unit_iff _ _ _).mpr ⟨hx,(rows_iff _ _ _ _ _).mpr (by simp)⟩)
    exact sub_nonpos.mp (h1.trans (Rat.cast_nonpos.mpr hz))
  intro hp
  obtain ⟨hx,hr⟩ := (unit_iff _ _ _).mp (verified_primal h)
  have h1 := ((rows_iff _ _ _ _ _).mp hr i (by simp)).trans (hp _ hx)
  simp only [Pi.one_apply,Rat.cast_one] at h1
  exact Rat.cast_nonpos.mp (show (u.z:ℝ) ≤ 0 by linarith)

def validate (f : Provider) (b : ℕ) (D : Data n k) (a : QV n) : Bool :=
  decide (feasibleQ a ∧ (∀ i j t, t ≠ i → 0 < (D i j).coeff t) ∧
    (∀ i j, 0 ≤ low (D i j)) ∧ ∀ i, let u := f (rangeJob D i)
    shortCheck (b+1) _ u = true ∧ u.z ≤ 0)

theorem validate_iff (f : Provider) (hf : Standard f) (hi : Input b D a) :
    validate f b D a = true ↔ feasibleQ a ∧ Valid D := by
  simp only [validate,decide_eq_true_eq,Valid]
  have h (i : Fin n) := (range_cost hi i).reply hf
  simp only [fun i => (h i).2.2.1,true_and,fun i => range_reply D i _ (h i).1]

def complete (f : Provider) (b : ℕ) (D : Data n k) (a : QV n) :=
  if validate f b D a then some (reduceLP f b D a) else none

theorem complete_spec [NeZero n] (f : Provider) (hf : Standard f) (hi : Input b D a)
    (r : Meter) (hr : complete f b D a = some r) :
    ∃ hd : Valid D, feasibleQ a ∧
      (r.answer = true ↔ (economy D hd).Core (liftQ a)) ∧
      r.calls ≤ 3*n+2 ∧ r.volume ≤ communication n k b ∧ r.verified = true := by
  unfold complete at hr
  split at hr
  next h =>
    obtain ⟨ha,hd⟩ := (validate_iff f hf hi).mp h
    obtain rfl := Option.some.inj hr
    obtain ⟨_,hh,hb⟩ := reduction f hf D hd a ha hi
    exact ⟨hd,ha,hh,hb⟩
  contradiction

end PublicGoods.Exact.Bits
