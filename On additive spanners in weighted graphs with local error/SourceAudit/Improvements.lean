import LocalError.Improvement
import LocalError.Exposure

/-! Individual set-off counts. A weak improvement of δ transforms every
feasible old distance bound r into the new bound r−δ. This also handles
infinite old distances. The strict drops in the paper imply this version. -/
namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} {N : Network V} {H K : Finset (Sym2 V)} {a x : V} {δ : ℝ}

def Improves (N : Network V) (H K : Finset (Sym2 V)) (a x : V) (δ : ℝ) : Prop :=
  ∀ r, N.Route H a x r → N.Route K a x (r - δ)

theorem Drop.improves (hd : N.Drop H K a x δ) : N.Improves H K a x δ := by
  obtain ⟨b,hb,hn⟩ := hd
  intro r hr
  exact hb.weaken (by linarith [lt_of_not_ge (show ¬ r ≤ b+δ from fun h => hn (hr.weaken h))])

/-- The charged indices can be an arbitrary finite subset of the updates
after set-off. Skipped updates need only preserve edges. The bound is on
the actual number of improvements, irrespective of the potential used. -/
theorem afterSetOff (p : N.G.Walk a x) (hp : N.Short p)
    (G : ℕ → Finset (Sym2 V)) (inc : Monotone G) (W : ℕ → ℝ) (order : Monotone W)
    (hw : 0 < W 0) (B D : ℝ) (hd : 0 ≤ D) (start : N.Close (G 0) a x (B*W 0))
    (S : Finset ℕ) (steps : ∀ i ∈ S, N.Improves (G i) (G (i+1)) a x (D*W i)) :
    (S.card : ℝ) * D ≤ B := by
  have run (n : ℕ) : N.Route (G n) a x
      (N.cost p + B*W 0 - ((S.filter (· < n)).card : ℝ) * D * W 0) := by
    induction n with
    | zero => simpa using start p
    | succ n ih =>
      by_cases h : n ∈ S
      · have eq : S.filter (· < n+1) = insert n (S.filter (· < n)) := by
          ext i
          simp only [mem_filter,mem_insert]
          rcases eq_or_ne i n with rfl | hne
          · simp [h]
          · simp only [hne,false_or]
            exact and_congr_right fun _ => by omega
        rw [eq,card_insert_of_notMem (by simp),Nat.cast_add,Nat.cast_one]
        apply (steps n h _ ih).weaken
        linarith [mul_le_mul_of_nonneg_left (order (Nat.zero_le n)) hd]
      · have eq : S.filter (· < n+1) = S.filter (· < n) := by
          ext i
          simp only [mem_filter]
          apply and_congr_right
          intro hi
          have hne : i ≠ n := by rintro rfl; contradiction
          omega
        rw [eq]
        exact ih.mono (inc (Nat.le_succ n))
  let m := S.sup id + 1
  have eq : S.filter (· < m) = S := filter_true_of_mem (fun i hi =>
    Nat.lt_succ_of_le (le_sup (f := id) hi))
  have h := run m
  rw [eq] at h
  obtain ⟨q,_,hq⟩ := h
  exact le_of_mul_le_mul_right (by linarith [hp q] : S.card * D * W 0 ≤ B * W 0) hw

/-- From the set-off event of Lemma 11, at most two later weak
quarter-ε improvements are possible, with no inverse-ε factor. -/
theorem afterEleven (p : N.G.Walk a x) (hp : N.Short p)
    (G : ℕ → Finset (Sym2 V)) (inc : Monotone G) (W : ℕ → ℝ) (order : Monotone W)
    (hw : 0 < W 0) {ε : ℝ} (he : 0 < ε) (start : N.Close (G 0) a x (ε*W 0/2))
    (S : Finset ℕ) (steps : ∀ i ∈ S, N.Improves (G i) (G (i+1)) a x (ε*W i/4)) :
    S.card ≤ 2 := by
  have h := afterSetOff p hp G inc W order hw (ε/2) (ε/4) (by positivity)
    (by rwa [div_mul_eq_mul_div]) S (by simpa only [div_mul_eq_mul_div] using steps)
  have hb : (S.card : ℝ) ≤ 2 := le_of_mul_le_mul_right (by linarith : S.card * ε ≤ 2 * ε) he
  exact_mod_cast hb

variable [DecidableEq V]
/-- For original ordered demands in Figures 4–5, the displayed error
relative to the current peak gives satisfaction at the pair's OWN peak.
Smaller peaks were processed earlier. Auxiliary subdivision points are
only subject to the stage bounds, with no invented demand order. -/
theorem Family.caption (f : Family N) (Q : Finset (V × V)) (z : V × V)
    (order : ∀ y ∈ Q, N.peak (f.path z) ≤ N.peak (f.path y))
    {c r : ℝ} (hc : 0 ≤ c) (done : ∀ y ∉ Q, N.Good H y c) (inc : H ⊆ K)
    (close : N.Close K a x r) (hr : r ≤ c*N.peak (f.path z)) : N.Good K (a,x) c := by
  intro q hq
  by_cases h : (a,x) ∈ Q
  · exact (close q).weaken (add_le_add le_rfl
      (hr.trans (mul_le_mul_of_nonneg_left ((order _ h).trans (f.low _ q hq)) hc)))
  exact (done _ h q hq).mono inc

end LocalError.Network
