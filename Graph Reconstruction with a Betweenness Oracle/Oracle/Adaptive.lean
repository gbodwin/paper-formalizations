import Oracle.Schedule

namespace Oracle
open SimpleGraph Classical
noncomputable section
variable {V : Type} {P : SimpleGraph V → Prop} {C p : ℕ} {ε : ℚ}

/-- A single algorithm independent of D, with zero error. The degree-dependent
query bound holds with probability at least 1-ε, uniformly per valid input.
The output score upper-bounds every run's actual query count by Meter. -/
def UnknownDegree (P : SimpleGraph V → Prop) (cost : ℕ → ℕ) (ε : ℚ) :=
  ∃ k, ∃ t : Program V (SimpleGraph V × ℕ) k, t.Meter Prod.snd 0 ∧
    ∀ G, P G → t.E G (fun a => bit (a.1 ≠ G)) ≤ 0 ∧
      ∀ D, 0 < D → Bound G D →
        t.E G (fun a => bit (cost D < a.2)) ≤ ε

theorem adapt_degree [Fintype V] (hc : 2*Fintype.card V ≤ C) (hp : 0 < p)
    (pos : 0 ≤ ε)
    (gen : ∀ d, 0 < d → d ≤ Fintype.card V + 1 →
      Solves (fun G => P G ∧ Bound G d) (fun G H => H = G) (C*d^p) ε)
    (check : ∀ d, 0 < d → d ≤ Fintype.card V + 1 →
      ∀ H, P H → Bound H d → Learns P (fun G => G = H) (C*d^p)) :
    UnknownDegree P (fun D => 4*(C*(2*D)^p)) ε := by
  let F (i : ℕ) := C*(2^i)^p
  have double (i) : 2*F i ≤ F (i+1) := by
    unfold F
    rw [pow_succ,mul_pow,mul_comm 2 (C * _),← Nat.mul_assoc C]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow hp.ne' 2)
  have big (i) (w : Fintype.card V ≤ 2^i) : 4*Fintype.card V^2 ≤ 2*F i := by
    have u := w.trans (Nat.le_self_pow hp.ne' _)
    unfold F
    nlinarith [Nat.mul_le_mul hc u]
  have step (i) (h : 2^i < Fintype.card V) : Attempt P (2^i) (2*F i) ε :=
    checked_attempt (gen _ (by positivity) (by omega)) (check _ (by positivity) (by omega))
  obtain ⟨k,t,meter,ok⟩ := schedule (j := 0) step double big pos
    (Nat.log 2 (Fintype.card V)+1) (by
      rw [zero_add]; exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le)
  refine ⟨k,t,meter,fun G h => ⟨(ok G h).1,?_⟩⟩
  intro D hd b
  let i := Nat.log 2 D + 1
  have low : D < 2^i := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have high : 2^i ≤ 2*D := by
    unfold i
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hd.ne')
  have le : F i ≤ C*(2*D)^p := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _)
  apply le_trans _ ((ok G h).2 i (Nat.zero_le _) (fun v Y a => (b v Y a).trans low.le))
  apply Program.mono
  intro x
  change bit (4*(C*(2*D)^p) < x.2) ≤ _
  unfold bit
  split <;> split <;> first | omega | norm_num

/-- Unknown-degree form of Theorem 21 via deterministic verification.
The candidate procedure still has the original calibrated error term. -/
theorem adaptive21 (V : Type) [Fintype V] (c : ℕ) :
    let n := Fintype.card V
    UnknownDegree (fun G : SimpleGraph V => G.Connected)
      (fun D => 4*(2500000*(Nat.sqrt n+1)^3*(budget n (c+1))^6*(2*D)^4))
      (1/((n:ℚ)+1)^(c+1)) := by
  intro n
  have jp : 0 < budget n (c+1) := by have := budget_large n (c+1); omega
  apply adapt_degree _ (by decide : 0 < 4) (by positivity)
  · intro d hd u
    rw [mul_right_comm _ _ (d^4)]
    exact bounded V hd u (c+1)
  · intro d hd u H h b
    rw [mul_right_comm _ _ (d^4)]
    exact verify21 ⟨h,b⟩ hd u c
  · change 2*n ≤ _
    apply le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < budget n (c+1)^6 by positivity))
    have hi : n ≤ (Nat.sqrt n+1)^3 := by
      apply le_trans _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 3))
      rw [sq]; exact (Nat.lt_succ_sqrt _).le
    exact Nat.mul_le_mul (by decide) hi

/-- The same doubling guarantee retains the quadratic degree exponent
for connected geodetic inputs. -/
theorem adaptive28 (V : Type) [Fintype V] (c : ℕ) :
    let n := Fintype.card V
    UnknownDegree (fun G : SimpleGraph V => G.Connected ∧ Geodetic G)
      (fun D => 4*(301000*n*(budget n c)^3*(2*D)^2))
      (1/((n:ℚ)+1)^c) := by
  intro n
  have jp : 0 < budget n c := by have := budget_large n c; omega
  apply adapt_degree _ (by decide : 0 < 2) (by positivity)
  · intro d hd u
    rw [mul_right_comm _ _ (d^2)]
    let pack (f : V → V → Prop) :=
      if h : ∃ G : SimpleGraph V, G.Adj = f then h.choose else (⊥ : SimpleGraph V)
    apply ((unique_paths V hd u c).restrict
      (Q := fun G => (G.Connected ∧ Geodetic G) ∧ Bound G d)
      (fun _ p => ⟨p.1.1,p.2,p.1.2⟩)).post pack
    rintro G _ _ rfl
    have e : ∃ H : SimpleGraph V, H.Adj = G.Adj := ⟨G,rfl⟩
    simp only [pack,dite_eq_left e]
    exact SimpleGraph.ext e.choose_spec
  · intro d hd _ H p b
    rw [mul_right_comm _ _ (d^2)]
    exact verify28 p b hd c
  · exact (Nat.mul_le_mul_right n (by decide : 2 ≤ 301000)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))

end
end Oracle
