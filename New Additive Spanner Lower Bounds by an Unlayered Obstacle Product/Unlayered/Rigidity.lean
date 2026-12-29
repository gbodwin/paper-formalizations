import Unlayered.Base

namespace Unlayered.Base
variable {V : Type*} {G : SimpleGraph V} {s t : V} {F : V → ℤ} {M : ℤ}

/-- A common upper bound on each step controls every competing walk. -/
theorem walk_bound (h : ∀ ⦃u w⦄, G.Adj u w → F w - F u ≤ M)
    (p : G.Walk s t) : F t - F s ≤ p.length * M := by
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih,h e]

theorem tight_unique (hm : 0 < M)
    (h : ∀ ⦃u w⦄, G.Adj u w → F w - F u ≤ M)
    (he : ∀ ⦃u v w⦄, G.Adj u v → G.Adj u w → F v - F u = M → F w - F u = M → v = w)
    (p : G.Walk s t) (hp : F t - F s = p.length * M)
    (q : G.Walk s t) (hq : q.length ≤ p.length) : q = p := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons => simp at hq
  | @cons u v t e p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one] at hp
    cases q with
    | nil =>
      have hn : 0 ≤ (p.length : ℤ) := by omega
      linarith [mul_nonneg hn hm.le]
    | @cons _ w _ f q =>
      simp only [SimpleGraph.Walk.length_cons, Nat.add_le_add_iff_right] at hq
      have hm' := mul_le_mul_of_nonneg_right (show (q.length : ℤ) ≤ p.length by omega) hm.le
      have hv : F v - F u = M := by linarith only [hp,h e,walk_bound h p]
      have hw : F w - F u = M := by linarith only [hp,h f,walk_bound h q,hm']
      have eq := he e f hv hw
      subst w
      have eq' := ih (by linarith only [hp,hv]) q hq
      rw [eq']

/-- Signed generators suffice. Edges not lying on a canonical path may be pruned. -/
def Generated (G : SimpleGraph V) (x y : V → ℤ) (W : Set (ℤ × ℤ)) :=
  ∀ ⦃u w⦄, G.Adj u w →
    (x w - x u, y w - y u) ∈ W ∨ (x u - x w, y u - y w) ∈ W

/-- Lemma 3.5 for a base graph whose directions have strict supports. -/
theorem canonical_unique {W : Set (ℤ × ℤ)} {x y : V → ℤ}
    (hinj : ∀ u w, x u = x w → y u = y w → u = w)
    (hg : Generated G x y W) {v : ℤ × ℤ} {a b : ℤ} (hv : Exposes W v a b)
    (p : G.Walk s t) (hx : x t - x s = p.length * v.1)
    (hy : y t - y s = p.length * v.2)
    (q : G.Walk s t) (hq : q.length ≤ p.length) : q = p := by
  let F (u : V) := a*x u + b*y u
  let M := a*v.1 + b*v.2
  have step : ∀ ⦃u w⦄, G.Adj u w →
      F w - F u ≤ M ∧ (F w - F u = M → (x w - x u, y w - y u) = v) := by
    intro u w e
    unfold F M
    rcases hg e with h|h
    · obtain ⟨_,h₁,h₂⟩ := hv.2 _ h
      dsimp only at h₁ h₂
      exact ⟨by linarith only [h₁], fun he => h₂ (by linarith only [he])⟩
    · have hn := (hv.2 _ h).1
      dsimp only at hn
      constructor
      · linarith only [hn]
      · intro hh
        exfalso
        linarith only [hh,hn]
  apply tight_unique (F := F) hv.1 (fun _ _ e => (step e).1) _ p _ q hq
  · intro u v w e f h₁ h₂
    have eq := ((step e).2 h₁).trans ((step f).2 h₂).symm
    exact hinj _ _ (by have := congrArg Prod.fst eq; dsimp at this; omega)
      (by have := congrArg Prod.snd eq; dsimp at this; omega)
  · unfold F
    linarith only [congrArg (a * ·) hx, congrArg (b * ·) hy]

/-- Same direction and a shared vertex determine the start in the thin slab. -/
theorem origin {sx sy tx ty dx dy i j r : ℤ}
    (hs : 1 ≤ sx) (ht : 1 ≤ tx) (hs' : 2*sx ≤ r) (ht' : 2*tx ≤ r)
    (hd : r ≤ 2*dx) (hx : sx + i*dx = tx + j*dx)
    (hy : sy + i*dy = ty + j*dy) : i = j ∧ sx = tx ∧ sy = ty := by
  have he : i = j := by
    have hd' : 0 ≤ dx := by omega
    rcases lt_trichotomy i j with h|h|h
    · linarith [mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) hd']
    · exact h
    · linarith [mul_le_mul_of_nonneg_right (show j+1 ≤ i by omega) hd']
  subst j
  exact ⟨rfl,by omega,by omega⟩

/-- Lemma 3.3, sharing an undirected edge determines direction and origin. -/
theorem owner {s t v w : ℤ × ℤ} {i j r : ℤ}
    (hs : 1 ≤ s.1) (ht : 1 ≤ t.1) (hs' : 2*s.1 ≤ r) (ht' : 2*t.1 ≤ r)
    (hv : r ≤ 2*v.1) (hw : r ≤ 2*w.1)
    (he : let a := (s.1+i*v.1,s.2+i*v.2)
          let b := (t.1+j*w.1,t.2+j*w.2)
          (a = b ∧ a+v = b+w) ∨ (a = b+w ∧ a+v = b)) :
    v = w ∧ s = t ∧ i = j := by
  dsimp only at he
  rcases he with ⟨h,h'⟩ | ⟨h,h'⟩
  · rw [h] at h'
    have eq := add_left_cancel h'
    subst w
    obtain ⟨ha,hb,hc⟩ := origin hs ht hs' ht' hv (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact ⟨rfl,Prod.ext hb hc,ha⟩
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.fst h'
    simp only [Prod.fst_add] at h₁ h₂
    omega

end Unlayered.Base
