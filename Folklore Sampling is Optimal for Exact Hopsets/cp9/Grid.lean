import Load

namespace BH
open Finset

theorem step_bound (k i d : ℕ) : step k i d ≤ d := by
  induction k generalizing i with
  | zero => exact le_rfl
  | succ k ih => simp only [step]; have := ih (i/2); omega

theorem cost_nonneg (k i x : ℕ) : 0 ≤ cost k i x := by
  have hz : step k i 0 = 0 := Nat.eq_zero_of_le_zero (step_bound k i 0)
  have hc : cost k i 0 = 0 := by simp [cost]
  have := slope k i 0 x
  simp only [hz,hc,Nat.cast_zero,mul_zero,zero_mul,sub_zero] at this
  exact (abs_nonneg _).trans this

def weight (k w i x : ℕ) : ℤ := 1 + 2*(w:ℤ)*w + cost k i x

theorem positive (k w i x : ℕ) : 0 < weight k w i x := by
  unfold weight
  nlinarith [cost_nonneg k i x]

variable {V : Type} {k w : ℕ} {h r : V → ℕ}

def Forward (k w : ℕ) (h r : V → ℕ) : Graph V := fun u v c =>
  h v = h u + 1 ∧ ∃ x, r v = r u + x ∧ c = weight k w (h u) x

def grid (k w : ℕ) (h r : V → ℕ) : Graph V := fun u v c =>
  Forward k w h r u v c ∨ Forward k w h r v u c

def bias (k w d i : ℕ) : ℤ := weight k w i (step k i d) - 2*(d:ℤ)*step k i d

def potential (k w d : ℕ) (h r : V → ℕ) (v : V) : ℤ :=
  (∑ i ∈ range (h v), bias k w d i) + 2*(d:ℤ)*r v

theorem local_gap {u v : V} {c : ℤ} (d : Fin w) (e : Forward k w h r u v c) :
    let f := potential k w d.val h r
    f u < f v ∧ f v ≤ f u + c ∧ 0 < c ∧
    (f v = f u + c ↔ r v = r u + step k (h u) d.val) := by
  obtain ⟨hl,x,hx,rfl⟩ := e
  dsimp only [potential]
  rw [hl,sum_range_succ,hx,Nat.cast_add]
  let a := step k (h u) d.val
  have ha : (a:ℤ) ≤ d.val := by exact_mod_cast step_bound k (h u) d.val
  have hd : (d.val:ℤ) < w := by exact_mod_cast d.isLt
  have hb : 0 < bias k w d.val (h u) := by
    unfold bias weight
    nlinarith [cost_nonneg k (h u) a, mul_le_mul_of_nonneg_left ha (Int.natCast_nonneg d.val)]
  have hs := slope k (h u) d.val x
  dsimp only at hs
  refine ⟨by nlinarith, ?_, positive _ _ _ _, ?_⟩
  · unfold bias weight
    linarith [abs_nonneg ((x:ℤ)-a)]
  constructor
  · intro ht
    unfold bias weight at ht
    have he : |(x:ℤ)-a| ≤ 0 := by linarith
    have := abs_nonpos_iff.mp he
    change r u + x = r u + a
    omega
  · intro ht
    rw [Nat.add_left_cancel ht]
    unfold bias
    ring

theorem calibrated (k : ℕ) (h r : V → ℕ) (j : Label w) :
    Calibration (grid k w h r) h (onRoute k h r j) (potential k w j.2.val h r) := by
  constructor
  · intro u v c e
    rcases e with e|e
    · exact (local_gap j.2 e).2.1
    · have := local_gap j.2 e; dsimp only at this; omega
  · intro u v c e eq hu
    rcases e with e|e
    · have hv := (local_gap j.2 e).2.2.2.mp eq
      refine ⟨e.1,?_⟩
      unfold onRoute at *
      rw [hv,hu,e.1,disp_succ,add_assoc]
    · have := local_gap j.2 e; dsimp only at this; omega

theorem walk_exists (G : Graph V) (f : V → ℤ) (p : ℕ → V) (L : ℕ)
    (next : ∀ t < L, ∃ c, G (p t) (p (t+1)) c ∧ f (p (t+1)) = f (p t) + c) :
    ∃ c, Walk G (p 0) (p L) c L ∧ f (p L) = f (p 0) + c := by
  induction L generalizing p with
  | zero => exact ⟨0,.nil _,by simp⟩
  | succ L ih =>
    obtain ⟨c,hc,he⟩ := next 0 (by omega)
    obtain ⟨a,pa,ea⟩ := ih (fun i => p (i+1)) (fun i hi => next (i+1) (by omega))
    exact ⟨c+a,.cons hc pa,by change f (p (L+1)) = f (p 1) + a at ea; change f (p 1) = f (p 0) + c at he; omega⟩

theorem grid_lower (k w : ℕ) (h r : V → ℕ) (hh : ∀ v, h v ≤ 2^k)
    (full : ∀ i ≤ 2^k, ∀ y < 2*w, ∃ v, h v = i ∧ r v = y)
    (D : ℕ) (H : Finset (V × V)) (sol : Exact (grid k w h r) H D) :
    w*w*2^k ≤ w*w*D + H.card*(5*2^k) := by
  have pack := packing (h:=h) (L:=2^k) sol (fun j : Label w => onRoute k h r j)
    (load := load_bound k h r hh)
  simp only [Label,Fintype.card_prod,Fintype.card_fin] at pack
  apply pack
  intro j
  let f := potential k w j.2.val h r
  have points (t : ℕ) : ∃ v, h v = min t (2^k) ∧
      r v = j.1.val + disp k j.2.val (min t (2^k)) := by
    apply full _ (min_le_right _ _)
    have := disp_le j.2.val (min_le_right t (2^k))
    omega
  let p := fun t => (points t).choose
  have at_t (t) (ht : t ≤ 2^k) : h (p t) = t ∧ r (p t) = j.1.val + disp k j.2.val t := by
    simpa only [min_eq_left ht,p] using (points t).choose_spec
  have next (t) (ht : t < 2^k) : ∃ c, grid k w h r (p t) (p (t+1)) c ∧
      f (p (t+1)) = f (p t) + c := by
    have ht0 := at_t t ht.le
    have ht1 := at_t (t+1) ht
    have hr : r (p (t+1)) = r (p t) + step k (h (p t)) j.2.val := by
      rw [ht0.1, ht0.2, ht1.2, disp_succ, add_assoc]
    have e : Forward k w h r (p t) (p (t+1)) (weight k w (h (p t)) (step k (h (p t)) j.2.val)) :=
      ⟨by rw [ht0.1,ht1.1],_,hr,rfl⟩
    exact ⟨_,Or.inl e,(local_gap j.2 e).2.2.2.mpr hr⟩
  obtain ⟨c,hc,eq⟩ := walk_exists _ _ _ _ next
  have start := at_t 0 (Nat.zero_le _)
  exact ⟨f,p 0,p (2^k),c,calibrated k h r j,by unfold onRoute; rw [start.1,start.2],
    start.1,(at_t _ le_rfl).1,hc,eq⟩
end BH
#print axioms BH.grid_lower
