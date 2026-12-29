import Oracle.VerifyGraph

namespace Oracle
open SimpleGraph Classical
noncomputable section
variable {V A B : Type} {k l n : ℕ}

namespace Program
/-- All transcripts, including arbitrary answers and draws, satisfy the reported
upper bound. The counter increments once at each query, never at a draw. -/
def Meter (score : A → ℕ) (spent : ℕ) : {k : ℕ} → Program V A k → Prop
  | _, .ret a => spent ≤ score a
  | _, .ask _ _ _ t u => t.Meter score (spent+1) ∧ u.Meter score (spent+1)
  | _, .draw _ _ f => ∀ x, (f x).Meter score spent

theorem meter_pad (t : Program V A k) (score : A → ℕ) (spent m : ℕ) :
    (t.pad m).Meter score spent ↔ t.Meter score spent := by
  induction t generalizing spent with
  | ret => simp [Meter,pad]
  | ask _ _ _ _ _ ih jh => simp [pad,Meter,ih,jh]
  | draw _ _ _ ih => simp [pad,Meter,ih]

theorem meter_less (t : Program V A k) (score : A → ℕ) {a b : ℕ}
    (h : t.Meter score b) (le : a ≤ b) : t.Meter score a := by
  induction t generalizing a b with
  | ret => exact le.trans h
  | ask _ _ _ _ _ ih jh => exact ⟨ih h.1 (by omega),jh h.2 (by omega)⟩
  | draw _ _ _ ih => exact fun x => ih x (h x) le

theorem meter_bind (t : Program V A k) (f : A → Program V B l) (score : B → ℕ)
    (spent : ℕ) (h : ∀ a, (f a).Meter score (spent+k)) :
    (t.bind f).Meter score spent := by
  induction t generalizing spent with
  | @ret j a =>
    simp only [bind]
    generalize_proofs g
    generalize l+j = m at g ⊢
    subst m
    rw [meter_pad]
    exact meter_less _ _ (h a) (by omega)
  | @ask j x y z t u ih jh =>
    rw [bind,Meter]
    rw [show spent+(j+1) = spent+1+j by omega] at h
    exact ⟨ih _ h,jh _ h⟩
  | draw _ _ _ ih => exact fun x => ih x _ h

theorem meter_map (t : Program V A k) (score : A → ℕ) (a : t.Meter score n)
    (f : A → B) (s : B → ℕ) (m : ℕ) (eq : ∀ x, s (f x) = score x + m) :
    (t.bind (fun x => .ret (k := 0) (f x))).Meter s (n+m) := by
  induction t generalizing n with
  | @ret j x =>
    simp only [bind]
    generalize_proofs g
    generalize 0+j = b at g ⊢
    subst b
    rw [meter_pad,Meter,eq]
    exact Nat.add_le_add_right a _
  | ask _ _ _ _ _ ih jh =>
    rw [bind,Meter,show n+m+1 = n+1+m by omega]
    exact ⟨ih a.1,jh a.2⟩
  | draw _ _ _ ih => exact fun x => ih x (a x)
end Program

/-- One bounded-depth attempt, padded if needed. An accepted graph is
always correct under P. An underestimated bound is allowed to give none. -/
def Attempt (P : SimpleGraph V → Prop) (d k : ℕ) (ε : ℚ) :=
  ∃ t : Program V (Option (SimpleGraph V)) k, ∀ G, P G →
    t.E G (fun a => bit (a ≠ none ∧ a ≠ some G)) ≤ 0 ∧
    (Bound G d → t.E G (fun a => bit (a = none)) ≤ ε)

variable {P : SimpleGraph V → Prop} {d : ℕ} {ε : ℚ}
theorem checked_attempt (gen : Solves (fun G => P G ∧ Bound G d) (fun G H => H = G) k ε)
    (check : ∀ H, P H → Bound H d → Learns P (fun G => G = H) k) :
    Attempt P d (2*k) ε := by
  have test (H : SimpleGraph V) :
      ∃ u : Tree V (Option (SimpleGraph V)) k, ∀ G, P G →
        (u.run G = none ∨ u.run G = some G) ∧
        (Bound G d → H = G → u.run G = some G) := by
    by_cases h : P H ∧ Bound H d
    · have dec : Learns P (fun G => if G = H then some H else none) k := by
        apply (check H h.1 h.2).post
        intro A _ B _ e
        simp only [e]
      obtain ⟨u,hu⟩ := dec
      refine ⟨u,fun G p => ?_⟩
      rw [hu G p]
      by_cases e : G = H
      · simp [e]
      · simp [e,Ne.symm e]
    · refine ⟨.done none,fun G p => ⟨.inl rfl,fun b e => (h (e.symm ▸ And.intro p b)).elim⟩⟩
  choose u hu using test
  obtain ⟨t,ht⟩ := gen
  rw [two_mul]
  refine ⟨t.bind (fun H => (u H).prog),fun G p => ⟨?_,?_⟩⟩
  · rw [Program.E_bind]
    apply le_trans _ (Program.const t (G := G) 0).le
    apply Program.mono
    intro H
    rw [Tree.exactE]
    rcases (hu H G p).1 with e|e <;> simp [e,bit]
  · intro b
    rw [Program.E_bind]
    apply le_trans _ (ht G ⟨p,b⟩)
    apply Program.mono
    intro H
    rw [Tree.exactE]
    by_cases e : H = G
    · rw [(hu H G p).2 b e]; simp [bit,e]
    · simpa [bit,e] using bit₁ ((u H).run G = none)

end
end Oracle
