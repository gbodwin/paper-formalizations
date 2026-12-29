import Models
noncomputable section
set_option autoImplicit false
namespace BBW.Extra.Compare
abbrev V := Fin 3
def E (x y : V) := x < y
def w (d : ℝ) (x y : V) : ℝ := if x = 0 ∧ y = 2 then d else 1
def direct : Path E 0 2 :=
  ⟨.cons (y := 2) (by unfold E; decide) (.nil 2),by simp [Walk.nodes]⟩
def via : Path E 0 2 :=
  ⟨.cons (y := 1) (by unfold E; decide) (.cons (y := 2) (by unfold E; decide) (.nil 2)),
    by simp [Walk.nodes]⟩
theorem pos {d : ℝ} (h : 0 < d) : Positive E (w d) := by
  intro i j _; unfold w; split <;> positivity

theorem dc (d : ℝ) : direct.val.cost (w d) = d := by simp [direct,w,Walk.cost]
theorem vc (d : ℝ) : via.val.cost (w d) = 2 := by norm_num [via,w,Walk.cost]

variable {i j : V}
def jumps (p : Walk E i j) := p.nodes = [0,2]
theorem cost (d : ℝ) (p : Walk E i j) :
    (jumps p ∧ i = 0 ∧ j = 2 ∧ p.cost (w d) = d) ∨
    (¬jumps p ∧ p.cost (w d) = (j.val:ℝ)-i.val) := by
  cases p with
  | nil => right; simp [jumps,Walk.nodes,Walk.cost]
  | @cons _ b _ e q =>
    change i.val < b.val at e
    cases q with
    | nil =>
      by_cases eq : i = 0 ∧ j = 2
      · obtain ⟨rfl,rfl⟩ := eq; left; simp [jumps,Walk.nodes,Walk.cost,w]
      right
      have h : j.val = i.val+1 := by
        have n : ¬(i.val = 0 ∧ j.val = 2) := fun t => eq ⟨Fin.ext t.1,Fin.ext t.2⟩
        omega
      refine ⟨?_,?_⟩
      · simpa [jumps,Walk.nodes] using eq
      simp [Walk.cost,w,eq,h]
    | @cons _ u _ f z =>
      change b.val < u.val at f
      have m : u.val ≤ j.val := monotone_walk Fin.val (fun _ _ h => h) z
      have ha : i = 0 := by apply Fin.ext; simp; omega
      have hb : b = 1 := by apply Fin.ext; simp; omega
      have hu : u = 2 := by apply Fin.ext; simp; omega
      have hc : j = 2 := by apply Fin.ext; simp; omega
      subst i b u j
      have hz : z = .nil 2 := by
        cases z with
        | nil => rfl
        | @cons _ l _ h _ => change 2 < l.val at h; omega
      subst z
      right
      norm_num [jumps,Walk.nodes,Walk.cost,w]

theorem ex {d : ℝ} (hd : 2 ≤ d) : Shortest (w d) via := by
  intro q; rw [vc]
  rcases cost d q.val with ⟨_,_,_,e⟩|⟨_,e⟩
  · rwa [e]
  rw [e]; norm_num

theorem jump {d : ℝ} (hd : d ≤ 2) : Shortest (w d) direct := by
  intro q; rw [dc]
  rcases cost d q.val with ⟨_,_,_,e⟩|⟨_,e⟩
  · rw [e]
  rw [e]; simpa using hd

theorem exactPres {d k : ℝ} (hd : 2 ≤ d) (hk : 2 < k) : Preserves E (w d) (w k) := by
  intro x y p hp q
  rcases cost k p.val with ⟨_,rfl,rfl,eq⟩|⟨ne,_⟩
  · have h := hp via
    rw [eq,vc] at h
    exact (hk.not_ge h).elim
  rw [((cost d p.val).resolve_left (fun h => ne h.1)).2]
  rcases cost d q.val with ⟨_,rfl,rfl,eq⟩|⟨_,eq⟩
  · rw [eq]; simpa using hd
  rw [eq]

theorem footnote1 :
    Common E (w 3) (w 2) 1 ∧ Preserves E (w 2) (w 3) ∧ ¬ Preserves E (w 3) (w 2) := by
  have h := exactPres (d := 2) (k := 3) le_rfl (by norm_num)
  refine ⟨fromAll h,h,fun s => ?_⟩
  have l := s direct (jump le_rfl) via
  rw [dc,vc] at l
  norm_num at l

theorem incomparable {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    (∃ g h, Positive E g ∧ Positive E h ∧ Preserves E g h ∧ ¬ TwoSided E g h b a) ∧
    (∃ g h, Positive E g ∧ Positive E h ∧ TwoSided E g h b a ∧ ¬ Preserves E g h ∧
      ¬ Approx b h via ∧ Shortest g via) := by
  constructor
  · refine ⟨w (2*a+1),w (2*b),pos (by linarith),pos (by linarith),
      exactPres (by linarith) (by linarith),fun s => ?_⟩
    have h : Approx b (w (2*b)) direct := by
      apply (approx_iff_distance (by linarith : 0 ≤ b) direct via (ex (by linarith))).mpr
      rw [dc,vc]; linarith
    have l := s direct h via
    rw [dc,vc] at l
    linarith
  have pb : 0 < b := by linarith
  refine ⟨w (2*a),w (1/b),pos (by linarith),pos (by positivity),?_,?_,?_,ex (by linarith)⟩
  · intro x y p _ q
    rcases cost (2*a) p.val with ⟨_,rfl,rfl,t⟩|⟨_,t⟩
    · rw [t]
      exact le_trans (by linarith : 2*a ≤ a*2) (mul_le_mul_of_nonneg_left
        (by simpa only [vc] using (ex (show 2 ≤ 2*a by linarith) q)) (by linarith))
    rw [t]
    refine le_trans ?_ (le_mul_of_one_le_left (q.val.nonneg (pos (by linarith))) ha.le)
    rcases cost (2*a) q.val with ⟨_,rfl,rfl,e⟩|⟨_,e⟩
    · rw [e]; norm_num; linarith
    rw [e]
  · intro s
    have l := s direct (jump ((div_le_iff₀ pb).mpr (by linarith))) via
    rw [dc,vc] at l
    linarith
  · intro s
    have l := s direct
    rw [vc,dc,mul_one_div_cancel pb.ne'] at l
    norm_num at l
end BBW.Extra.Compare
