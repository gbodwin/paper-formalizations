import Unique

noncomputable section
set_option autoImplicit false
namespace BBW.Cycles.Undirected
variable {N : ℕ} {i j : Level N} {a b : Fin 5} {x y : Node N 5}
abbrev U (x y : Node N 5) := Edge pent True x y

theorem symm (h : U x y) : U y x := by
  rcases h with h | ⟨_,h⟩
  · exact Or.inr ⟨trivial,h⟩
  · exact Or.inl h

def t (i : Level N) : ℝ := 3^(N-i.val)
def c (approx : Bool) (i : Level N) : ℝ := if approx then 3*t i else 3*t (0 : Level N)
def g (approx : Bool) (x y : Node N 5) : ℝ :=
  if x.1 = y.1 then t x.1 else c approx (min x.1 y.1)
variable (d : Bool)
theorem gsymm (x y : Node N 5) : g d x y = g d y x := by
  by_cases he : x.1 = y.1
  · simp [g,he]
  · simp [g,he,Ne.symm he,min_comm]

theorem tpos (i : Level N) : 0 < t i := by unfold t; positivity
theorem anti (h : i ≤ j) : t j ≤ t i := by
  apply pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num)
  exact Nat.sub_le_sub_left (show i.val ≤ j.val from h) N
theorem cge (i : Level N) : 3*t i ≤ c d i := by
  cases d
  · exact mul_le_mul_of_nonneg_left (anti (Fin.zero_le _)) (by norm_num)
  · exact le_rfl
theorem far (hne : x.1 ≠ y.1) : 3*t x.1 ≤ g d x y := by
  simp only [g,hne, ↓reduceIte]
  exact (mul_le_mul_of_nonneg_left (anti (min_le_left _ _)) (by norm_num)).trans (cge d _)
theorem lower (x y : Node N 5) : t x.1 ≤ g d x y := by
  by_cases he : x.1 = y.1
  · simp [g,he]
  · linarith [far d he,tpos x.1]
theorem positive : Positive (@U N) (g d) := fun x y _ => lt_of_lt_of_le (tpos x.1) (lower d x y)
theorem ratio (hij : Next i j) : t i = 3*t j := by
  unfold t
  have h : N - i.val = N - j.val + 1 := by unfold Next at hij; omega
  rw [h,pow_succ,mul_comm]

theorem step (e : U x y) : y.1.val ≤ x.1.val + 1 := by
  rcases e with (⟨h,_⟩ | ⟨h,_⟩) | ⟨_, (⟨h,_⟩ | ⟨h,_⟩)⟩
  · rw [h]; omega
  · exact le_of_eq h
  · rw [h]; omega
  · unfold Next at h; omega

theorem through (hij : Next i j) (p : Walk U x y) (hx : x.1 ≤ i) (hy : y.1 = j) :
    c d i ≤ p.cost (g d) := by
  induction p with
  | nil =>
    unfold Next at hij
    rw [hy] at hx
    change j.val ≤ i.val at hx
    omega
  | @cons u v w e q ih =>
    rw [Walk.cost]
    by_cases hv : v.1 ≤ i
    · exact le_add_of_nonneg_of_le ((positive d e).le) (ih hv hy)
    · have hs := step e
      have hu : u.1 = i := by
        apply Fin.ext
        change u.1.val ≤ i.val at hx
        change ¬ v.1.val ≤ i.val at hv
        omega
      have lt : i < v.1 := lt_of_not_ge hv
      have hc : g d u v = c d i := by simp [g,hu,lt.ne,min_eq_left lt.le]
      rw [hc]
      exact le_add_of_nonneg_right (q.nonneg (positive d))

def Near (a b : Fin 5) := pent.r a = b ∨ pent.r b = a
theorem local_adj (e : U (i,a) (i,b)) : Near a b := by
  rcases e with (⟨_,h⟩ | ⟨h,_⟩) | ⟨_, (⟨_,h⟩ | ⟨h,_⟩)⟩
  · exact Or.inl h
  · exact (Nat.ne_of_lt (Nat.lt_succ_self i.val) h).elim
  · exact Or.inr h
  · exact (Nat.ne_of_lt (Nat.lt_succ_self i.val) h).elim

theorem noChord : ∀ a : Fin 5, ¬ Near a (pent.r (pent.r a)) := by
  unfold Near; decide
theorem middle : ∀ a b : Fin 5, Near a b → Near b (pent.r (pent.r a)) → b = pent.r a := by
  unfold Near; decide

theorem localStart (p : Walk U (i,a) y) (ne : (i,a) ≠ y)
    (low : p.cost (g d) < 3*t i) :
    ∃ (b : Fin 5) (e : U (i,a) (i,b)) (q : Walk U (i,b) y),
      p = .cons e q ∧ t i + q.cost (g d) < 3*t i := by
  obtain ⟨⟨l,z⟩,e,q,rfl⟩ := p.start ne
  have same : i = l := by
    by_contra h
    have hf : 3*t i ≤ g d (i,a) (l,z) := far (x := (i,a)) (y := (l,z)) d h
    rw [Walk.cost] at low
    linarith [q.nonneg (positive d)]
  subst l
  exact ⟨z,e,q,rfl,by simpa [Walk.cost,g] using low⟩

theorem tooSmall (p : Walk U (i,a) y) (low : p.cost (g d) < t i) : (i,a) = y := by
  by_contra h
  obtain ⟨z,e,q,rfl⟩ := p.start h
  have b : t i ≤ g d (i,a) z := lower d (i,a) z
  rw [Walk.cost] at low
  linarith [q.nonneg (positive d)]

theorem twoSteps (p : Walk U (i,a) (i,pent.r (pent.r a))) (simple : p.nodes.Nodup)
    (low : p.cost (g d) < 3*t i) :
    p = .cons (horiz i a) (.cons (horiz i _) (.nil _)) := by
  obtain ⟨b,e,q,rfl,hq⟩ := localStart d p (by simp [pent.move2]) low
  have ne : b ≠ pent.r (pent.r a) := by
    intro h; subst b
    exact noChord a (local_adj e)
  obtain ⟨z,f,r,rfl,hr⟩ := localStart d q (by simp [ne]) (by linarith [tpos i])
  have he := tooSmall d r (by
    rw [Walk.cost] at hq
    have h : g d (i,b) (i,z) = t i := by simp [g]
    linarith)
  have hz := (Prod.mk.inj he).2
  subst z
  have hb := middle a b (local_adj e) (local_adj f)
  subst b
  have hh := r.loop (List.nodup_cons.mp (List.nodup_cons.mp simple).2).2
  subst r
  rfl

theorem crossCost (hij : Next i j) (a b : Fin 5) : g d (i,a) (j,b) = c d i := by
  have lt : i < j := by change i.val < j.val; unfold Next at hij; omega
  simp [g,lt.ne,min_eq_left lt.le]

theorem competitor (hij : Next i j) (a : Fin 5)
    (q : Path U (i,a) (j,pent.r (pent.r (pent.c a)))) (ne : blue pent True hij a ≠ q) :
    c d i + 3*t j ≤ q.val.cost (g d) := by
  have lt : i < j := by change i.val < j.val; unfold Next at hij; omega
  rcases q with ⟨q,hs⟩
  obtain ⟨⟨l,b⟩,e,p,rfl⟩ := q.start (by simp [lt.ne])
  change c d i + 3*t j ≤ g d (i,a) (l,b) + p.cost (g d)
  by_cases hl : l ≤ i
  · have hx : t i ≤ g d (i,a) (l,b) := lower d (i,a) (l,b)
    have hy : c d i ≤ p.cost (g d) := through d hij p hl rfl
    linarith [ratio hij]
  · have he : l = j := by
      have h : l.val ≤ i.val+1 := step e
      change ¬ l.val ≤ i.val at hl
      apply Fin.ext
      unfold Next at hij; omega
    subst l
    have hb : pent.c a = b := by
      rcases e with (⟨h,_⟩ | ⟨_,h⟩) | ⟨_, (⟨h,_⟩ | ⟨h,_⟩)⟩
      · exact (lt.ne h).elim
      · exact h
      · exact (lt.ne' h).elim
      · change i.val = j.val + 1 at h; unfold Next at hij; omega
    subst b
    rw [crossCost d hij]
    apply add_le_add_right
    by_contra! low
    have hp := twoSteps d p (List.nodup_cons.mp hs).2 low
    subst p
    exact ne rfl

theorem blueCost (hij : Next i j) (a : Fin 5) :
    (blue pent True hij a).val.cost (g d) = c d i + 2*t j := by
  simp only [blue, Walk.cost, crossCost d hij]
  simp [g,two_mul]

theorem lemma31 (hij : Next i j) (a : Fin 5) :
    UniqueApprox 1 (g false) (blue pent True hij a) := by
  refine Gap.unique ?_ le_rfl (positive false)
  intro q ne
  rw [blueCost]
  linarith [competitor false hij a q ne,tpos j]

theorem lemma33 (hij : Next i j) (a : Fin 5) :
    UniqueApprox (13/12) (g true) (blue pent True hij a) := by
  refine Gap.unique ?_ (by norm_num) (positive true)
  intro q ne
  rw [blueCost]
  have cost : c true i = 9*t j := by simp [c,ratio hij]; ring
  linarith [competitor true hij a q ne,tpos j]

theorem theorem15 (N : ℕ) :
    Fintype.card (Node N 5) = (N+1)*5 ∧
    (∀ x y : Node N 5, U x y → U y x) ∧ (∀ x y : Node N 5, g false x y = g false y x) ∧
    Positive (@U N) (g false) ∧
    ∀ h : Weight (Node N 5), Positive U h → Preserves U (g false) h →
      ∃ r, Aspect U h r ∧ (2 : ℝ)^N ≤ r := by
  refine ⟨by simp [Node,Level],fun _ _ => symm,gsymm false,positive false,?_⟩
  intro h hp pres
  obtain ⟨r,ar⟩ := aspect_exists ⟨_,_,horiz (S := pent) 0 0⟩ hp
  exact ⟨r,ar,lemma32 (fun _ _ hij a => (lemma31 hij a).keep (exact_oneSided pres)) ar⟩

theorem theorem18 (N : ℕ) (ε : ℝ) (he : ε ≤ 1/12) :
    Fintype.card (Node N 5) = (N+1)*5 ∧
    (∀ x y : Node N 5, U x y → U y x) ∧ (∀ x y : Node N 5, g true x y = g true y x) ∧
    Positive (@U N) (g true) ∧
    ∀ h : Weight (Node N 5), Positive U h → OneSided U (g true) h (1+ε) →
      ∃ r, Aspect U h r ∧ (2 : ℝ)^N ≤ r := by
  refine ⟨by simp [Node,Level],fun _ _ => symm,gsymm true,positive true,?_⟩
  intro h hp pres
  have weak : OneSided U (g true) h (13/12) := by
    intro u v p sh q
    exact (pres p sh q).trans
      (mul_le_mul_of_nonneg_right (by linarith) (q.val.nonneg (positive true)))
  obtain ⟨r,ar⟩ := aspect_exists ⟨_,_,horiz (S := pent) 0 0⟩ hp
  exact ⟨r,ar,lemma32 (fun _ _ hij a => (lemma33 hij a).keep weak) ar⟩

end BBW.Cycles.Undirected
