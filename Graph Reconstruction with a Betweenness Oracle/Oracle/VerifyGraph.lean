import Oracle.Certificate

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : ℕ}

theorem certify_rows (conn : G.Connected) (bd : Bound G D) (hd : 0 < D)
    (i : ℕ) (A : Finset V) :
    Cert G (fun H => H.Connected → ∀ a ∈ A, H.dist a = G.dist a)
      (A.card * cost16 i D (Fintype.card V)) := by
  have each (a : V) : Cert G (fun H => H.Connected → H.dist a = G.dist a)
      (cost16 i D (Fintype.card V)) := by
    obtain ⟨T,t,q⟩ := tree_cert i (fullStar conn a) bd hd
    rw [card_univ] at q
    exact q.imp fun H h c => funext fun v => (h (fullStar c a)).level t (mem_univ v)
  unfold Cert at each
  choose f u y w using each
  have test := batch (P := fun _ => True) A (fun H a => f a H) (fun a _ => u a)
  apply (Cert.matching test).imp
  intro H eq c a ha
  exact w a H (Eq.mpr (congrFun eq ⟨a,ha⟩) (y a)) c

/-- Existence of suitable centers for the public candidate. The probabilistic
method is applied only to G, and needs no queries to the hidden graph. -/
theorem good_centers (p : Model D G) (hd : 0 < D) (d : D ≤ Fintype.card V + 1) (c : ℕ) :
    let n := Fintype.card V
    ∃ A, target (Nat.sqrt n + 1) (limit (Nat.sqrt n+1) (budget n (c+1))) G A := by
  intro n
  let s := Nat.sqrt n+1
  let j := budget n (c+1)
  let i := boost j
  obtain ⟨r⟩ := p.1.nonempty
  have pos : 0 < (n:ℚ) := by exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty V from ⟨r⟩))
  obtain ⟨t,q⟩ := centers hd r s i j
  by_contra! h
  have err : (1:ℚ) ≤ loss23 i D n s j := by
    apply le_trans _ (q G p)
    change 1 ≤ t.E G (fun A => bit (¬target s (limit s j) G A))
    simp [bit,show ∀ A, ¬ target s (limit s j) G A from h]
  have upper : (1:ℚ) ≤ 1/((n:ℚ)+1)^(c+1) := by
    apply le_trans _ (high21 d (c+1))
    have := failure_pos i D n
    exact err.trans (le_add_of_nonneg_left (by positivity))
  have z : (1:ℚ) < ((n:ℚ)+1)^(c+1) := one_lt_pow₀ (by linarith) (Nat.succ_ne_zero _)
  exact (not_le.mpr z) (by simpa using (le_div_iff₀ (by positivity)).mp upper)

/-- Exact deterministic candidate verification. Only the proposed graph
has bounded degree. The hidden graph may have arbitrary degree. -/
theorem verify21 (p : Model D G) (hd : 0 < D) (d : D ≤ Fintype.card V + 1) (c : ℕ) :
    let n := Fintype.card V
    Learns (fun H => H.Connected) (fun H => H = G)
      (2500000*(Nat.sqrt n+1)^3*D^4*(budget n (c+1))^6) := by
  intro n
  let s := Nat.sqrt n+1
  let j := budget n (c+1)
  let i := boost j
  obtain ⟨A,ha,lim,ok⟩ := good_centers p hd d c
  have small (w) : (cluster G A w).card ≤ n / s :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by rw [Nat.mul_comm]; exact ok w (notMem_empty _))
  have cap (a) (_ : a ∈ A) : (cell G A a).card ≤ cellBound n D s := claim26 p.1 p.2 small a
  have q := (certify_rows p.1 p.2 hd i A).finishTest (local_reconstruction G A ha cap)
  apply q.weaken
  apply le_trans _ (queries21 hd (budget_large n (c+1)))
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ lim)
    (Nat.mul_le_mul_right _ lim)).trans (Nat.le_add_right _ _)

/-- Geodetic analogue. A matching tree determines ancestry. -/
theorem verify28 (p : G.Connected ∧ Geodetic G) (bd : Bound G D) (hd : 0 < D) (c : ℕ) :
    let n := Fintype.card V
    Learns (fun H => H.Connected ∧ Geodetic H) (fun H => H = G)
      (301000*n*D^2*(budget n c)^3) := by
  intro n
  obtain ⟨r⟩ := p.1.nonempty
  let X := (univ : Finset V)
  have S := fullStar p.1 r
  obtain ⟨T,t,q⟩ := tree_cert (boost (budget n c)) S bd hd
  rw [card_univ] at q
  have test := finish S bd hd _ _ le_rfl (rank_upper (n := X.card) (by omega : 0 < 3*D)).le
  rw [card_univ] at test
  apply Learns.weaken _ (queries28 hd (budget_large n c))
  apply (q.imp (Q := fun H => (H.Connected ∧ Geodetic H) → Spanning H r X T)
    (fun H h y => h (fullStar y.1 r))).finishTest
  have w (H : SimpleGraph V) (a : (H.Connected ∧ Geodetic H) ∧ Spanning H r X T) :
      Same G H r X ∧ Geodetic H := by
    have R := fullStar a.1.1 r
    exact ⟨⟨S,R,fun _ _ _ h => ⟨t.transfer a.2 S R p.2 h,a.2.transfer t R S a.1.2 h⟩⟩,a.1.2⟩
  apply (test.restrict w).post
  intro H _ K _ e
  apply SimpleGraph.ext
  funext a b
  simpa [induced] using (congrFun (congrFun e a) b).symm
end
end Oracle
