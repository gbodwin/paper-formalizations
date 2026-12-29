import DenseRAM
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}

def time (c : Config) (p : Cmd) (m : Mem) := (p.run c m).2
theorem seq_cost (c : Config) (p q : Cmd) (m : Mem) :
    time c (p >>ₛ q) m = time c p m + time c q (act c p m) + 1 := by
  simp only [time,act,Cmd.run]

theorem flat (c : Config) (p : Cmd) (m : Mem) (h : p.cost.d=0) (lo : p.cost.k ≤ k) :
    time c p m ≤ k := (run_le c p m).trans (by rw [Poly.bound,h,pow_zero,mul_one];exact lo)

theorem guard_cost (c : Config) (e : E) (p : Cmd) (m : Mem) :
    time c (guard e p) m = e.work+2+(if e.eval c m = 0 then 0 else time c p m) := by
  simp only [time,Cmd.run];split <;> simp

theorem simple_loop (r f : ℕ) {e : E} (ev : e.eval c m ≤ k)
    (body : E → Cmd) (hs : (body (ShortcutRAM.r r)).cost.d=0)
    (hb : e.work+7≤b) (hw : (body (ShortcutRAM.r r)).cost.k+8 ≤ b) :
    time c (doFor r f e body) m ≤ b+b*k := by
  let p := body (ShortcutRAM.r r)
  let z := min (f*(c.n+1)) (e.eval c m)
  have h := times_le c r (p.run c) m p.cost.k (fun s => flat c p s hs le_rfl) z
  have := Nat.mul_le_mul hw ((Nat.min_le_right (f*(c.n+1)) _).trans ev)
  change e.work+6+(times c r (p.run c) m z).2 ≤ _
  change p.cost.k+8 ≤ b at hw
  change (p.cost.k+8)*z ≤ _ at this
  omega

theorem loop_meter (r f : ℕ) {bound : E} (he : bound.eval c m = k)
    (hk : k ≤ f*(c.n+1)) (body : E → Cmd) (P : ℕ → Mem → ℕ → Prop)
    (init : P 0 m 1)
    (step : ∀ i < k, ∀ t w, P i t w →
      let s := setReg c t r i
      let p := body (ShortcutRAM.r r)
      P (i+1) (act c p s) (w+time c p s+8)) :
    ∃ w, P k (act c (doFor r f bound body) m) w ∧
      time c (doFor r f bound body) m = bound.work+6+w := by
  let z := times c r ((body (ShortcutRAM.r r)).run c) m
  have h (i : ℕ) (hi : i ≤ k) : P i (z i).1 (z i).2 := by
    induction i with
    | zero => exact init
    | succ j ih => exact step j hi _ _ (ih (by omega))
  simp only [time,act,doFor,Cmd.run,he,Nat.min_eq_right hk]
  exact ⟨_,h k le_rfl,rfl⟩

theorem bounded_time (r f : ℕ) {bound : E} (he : bound.eval c m = k)
    (hk : k ≤ f*(c.n+1)) (body : E → Cmd) (P : ℕ → Mem → Prop)
    (init : P 0 m) (W : ℕ → ℕ)
    (step : ∀ i < k, ∀ t, P i t →
      let s := setReg c t r i
      let p := body (ShortcutRAM.r r)
      P (i+1) (act c p s) ∧ time c p s ≤ W i) :
    P k (act c (doFor r f bound body) m) ∧
    time c (doFor r f bound body) m ≤ bound.work+7+8*k+∑ j ∈ Finset.range k, W j := by
  obtain ⟨w,⟨p,q⟩,eq⟩ := loop_meter r f he hk body
    (fun i t w => P i t ∧ w ≤ 1+8*i+∑ j ∈ Finset.range i, W j)
    ⟨init,by simp⟩ (by
      intro i hi t w h
      obtain ⟨u,v⟩ := step i hi t h.1
      refine ⟨u,?_⟩
      rw [Finset.sum_range_succ];have := h.2;omega)
  exact ⟨p,by omega⟩
end ShortcutRAM.Fast
