import Unique

noncomputable section
set_option autoImplicit false
namespace BBW.Cycles.Directed
variable {N : ℕ} {i j : Level N} {α : ℝ} {a b : Fin 3}
abbrev D (x y : Node N 3) := Edge tri False x y

/-- After scaling by (3α)^(N+1), the last triangle has unit edge cost. -/
def t (α : ℝ) (i : Level N) : ℝ := (3*α)^(N-i.val)
def g (α : ℝ) (x y : Node N 3) : ℝ :=
  if x.1 = y.1 then t α x.1 else 1/2

theorem tge (ha : 1 ≤ α) (i : Level N) : 1 ≤ t α i :=
  one_le_pow₀ (by linarith)

theorem positive (ha : 1 ≤ α) : Positive (@D N) (g α) := by
  intro x y _
  unfold g
  split
  · exact lt_of_lt_of_le zero_lt_one (tge ha _)
  · norm_num

theorem ratio (hij : Next i j) : t α i = 3 * α * t α j := by
  unfold t
  have h : N - i.val = N - j.val + 1 := by unfold Next at hij; omega
  rw [h,pow_succ,mul_comm]

theorem levels {x y : Node N 3} (p : Walk D x y) : x.1.val ≤ y.1.val := by
  induction p with
  | nil => exact le_rfl
  | cons e _ ih =>
    apply le_trans _ ih
    rcases e with (⟨he,_⟩ | ⟨he,_⟩) | ⟨h,_⟩
    · rw [he]
    · unfold Next at he; omega
    · contradiction

theorem within (w : Walk D (j,a) (j,b)) (hne : a ≠ b) :
    ∃ q : Walk D (j,tri.r a) (j,b), w = .cons (horiz j a) q := by
  obtain ⟨⟨l,c⟩,e,q,rfl⟩ := w.start (by simp [hne])
  rcases e with (⟨he,hc⟩ | ⟨he,_⟩) | ⟨h,_⟩
  · change j = l at he
    change tri.r a = c at hc
    subst l c
    exact ⟨q,rfl⟩
  · have h : l.val ≤ j.val := levels q
    change l.val = j.val + 1 at he
    omega
  · contradiction

theorem gap (ha : 1 ≤ α) (hij : Next i j) (a : Fin 3) :
    Gap α (g α) (blue tri False hij a) := by
  have ne : i ≠ j := by intro e; subst j; unfold Next at hij; omega
  rintro ⟨p,hp⟩ hdiff
  obtain ⟨⟨l,b⟩,e,q,rfl⟩ := p.start (by simp [ne])
  rcases e with (⟨he,hb⟩ | ⟨he,hb⟩) | ⟨h,_⟩
  · change i = l at he
    subst l
    have hq := q.nonneg (positive ha)
    have ht := mul_le_mul_of_nonneg_left (tge ha j) (show 0 ≤ α by linarith)
    simp [blue,Walk.cost,g,ne]
    rw [ratio hij]
    linarith
  · change l.val = i.val + 1 at he
    change tri.c a = b at hb
    have el : l = j := Fin.ext (he.trans (Eq.symm hij))
    subst l b
    obtain ⟨q₁,rfl⟩ := within q (tri.move2 _)
    obtain ⟨q₂,rfl⟩ := within q₁ (tri.move _)
    have hs := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hp).2).2).2
    have hh := q₂.loop hs
    subst q₂
    exact (hdiff rfl).elim
  · contradiction

theorem lemma23 (ha : 1 ≤ α) (hij : Next i j) (a : Fin 3) :
    UniqueApprox α (g α) (blue tri False hij a) :=
  (gap ha hij a).unique ha (positive ha)

theorem lemma21 (hij : Next i j) (a : Fin 3) :
    UniqueApprox 1 (g 1) (blue tri False hij a) := lemma23 le_rfl hij a

theorem theorem17 (N : ℕ) (ha : 1 ≤ α) :
    Fintype.card (Node N 3) = (N+1)*3 ∧ Positive (@D N) (g α) ∧
    ∀ h : Weight (Node N 3), Positive D h → OneSided D (g α) h α →
      ∃ r, Aspect D h r ∧ (2 : ℝ)^N ≤ r := by
  refine ⟨by simp [Node,Level],positive ha,?_⟩
  intro h hp pres
  obtain ⟨r,ar⟩ := aspect_exists ⟨_,_,horiz (S := tri) 0 0⟩ hp
  exact ⟨r,ar,lemma22 (fun _ _ hij a => (lemma23 ha hij a).keep pres) ar⟩

theorem theorem14 (N : ℕ) :
    Fintype.card (Node N 3) = (N+1)*3 ∧ Positive (@D N) (g 1) ∧
    ∀ h : Weight (Node N 3), Positive D h → Preserves D (g 1) h →
      ∃ r, Aspect D h r ∧ (2 : ℝ)^N ≤ r := by
  obtain ⟨card,pos,h⟩ := theorem17 N (le_refl (1 : ℝ))
  exact ⟨card,pos,fun w hw pres => h w hw (exact_oneSided pres)⟩

end BBW.Cycles.Directed
