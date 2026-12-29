import ShortcutComm.Cover
import ShortcutComm.TwoHop

/-! Shortest paths, their subpaths, and expansion through a transitive closure.
Indices outside a trace's declared range are never used in its guarantees. -/

namespace ShortcutComm

open Labels
variable {V : Type} {G F : Graph V} {x y z : V} {i j k d : ℕ} {f : ℕ → V}

structure Trace (G : Graph V) (x y : V) (k : ℕ) (f : ℕ → V) : Prop where
  start : f 0 = x
  finish : f k = y
  step : ∀ i < k, G (f i) (f (i+1))

theorem Walk.trace (h : Walk G x y k) : ∃ f, Trace G x y k f := by
  induction h with
  | nil x => exact ⟨fun _ => x,rfl,rfl,by simp⟩
  | @cons x y z k e _ ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨(fun i => Nat.casesOn i x f),rfl,hf.finish,?_⟩
    intro i hi
    cases i with
    | zero => exact (show G x (f 0) by rw [hf.start]; exact e)
    | succ i => exact hf.step i (by omega)

theorem Trace.segment (t : Trace G x y k f) (hl : i ≤ j) (hr : j ≤ k) :
    Walk G (f i) (f j) (j-i) := by
  induction j,hl using Nat.le_induction with
  | base => rw [Nat.sub_self]; exact .nil _
  | succ j hj ih =>
    rw [Nat.succ_sub hj]
    exact (ih (by omega)).snoc (t.step j (by omega))

theorem Trace.pref (t : Trace G x y k f) (hi : i ≤ k) : Walk G x (f i) i := by
  have w := t.segment (Nat.zero_le i) hi
  rw [t.start, Nat.sub_zero] at w
  exact w

theorem Trace.suff (t : Trace G x y k f) (hi : i ≤ k) : Walk G (f i) y (k-i) := by
  have w := t.segment hi le_rfl
  rw [t.finish] at w
  exact w

structure Shortest (G : Graph V) (x y : V) (k : ℕ) (f : ℕ → V) : Prop extends
    Trace G x y k f where
  least : ∀ d, Walk G x y d → k ≤ d

theorem Reach.shortest (h : Reach G x y) : ∃ k f, Shortest G x y k f := by
  classical
  change ∃ k, Walk G x y k at h
  obtain ⟨f,t⟩ := (Nat.find_spec h).trace
  exact ⟨_,f,t,fun _ w => Nat.find_min' h w⟩

theorem Shortest.distance (h : Shortest G x y k f) (hi : i ≤ k) (hj : j ≤ k)
    (w : Within G d (f i) (f j)) : j ≤ i + d := by
  obtain ⟨c,hc,p⟩ := w
  have := h.least _ (((h.pref hi).append p).append (h.suff hj))
  omega

theorem Shortest.unique (h : Shortest G x y k f) (hi : i ≤ k) (hj : j ≤ k)
    (he : f i = f j) : i = j := by
  have h1 := h.distance (d := 0) hi hj ⟨0,le_rfl,by rw [he]; exact .nil _⟩
  have h2 := h.distance (d := 0) hj hi ⟨0,le_rfl,by rw [he]; exact .nil _⟩
  omega

theorem Walk.before {ys : List V} (h : Walk G x y k) (p : Route G y ys) :
    ∃ xs, Route G x xs ∧ ∀ u ∈ y :: ys, u ∈ x :: xs := by
  induction h with
  | nil => exact ⟨_,p,fun _ a => a⟩
  | cons e _ ih =>
    obtain ⟨xs,hw,hm⟩ := ih p
    exact ⟨_ :: xs,.step e hw,fun u hu => List.mem_cons_of_mem _ (hm u hu)⟩

theorem Trace.expand (t : Trace F x y k f) (h : F ≤ Reach G) :
    ∃ xs, Route G x xs ∧ ∀ i ≤ k, f i ∈ x :: xs := by
  induction k generalizing x f with
  | zero =>
    refine ⟨[], .stop _, ?_⟩
    intro i hi
    have : i = 0 := by omega
    simp [this,t.start]
  | succ k ih =>
    have tail : Trace F (f 1) y k (fun i => f (i+1)) :=
      ⟨rfl,t.finish,fun i hi => t.step (i+1) (by omega)⟩
    obtain ⟨ys,p,hm⟩ := ih tail
    have w : Reach G x (f 1) := by
      rw [← t.start]
      exact h _ _ (t.step 0 (by omega))
    obtain ⟨_,w⟩ := w
    obtain ⟨xs,p',hm'⟩ := w.before p
    refine ⟨xs,p',?_⟩
    intro i hi
    cases i with
    | zero => rw [t.start]; exact List.mem_cons_self
    | succ i => exact hm' _ (hm i (by omega))

section
variable [DecidableEq V]

def window (f : ℕ → V) (a b : ℕ) : Finset V :=
  (Finset.range b).image fun i => f (a+i)

theorem mem_window {a b : ℕ} : z ∈ window f a b ↔ ∃ i, a ≤ i ∧ i < a+b ∧ f i = z := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range] at hi
    exact ⟨a+i,by omega,by omega,he⟩
  · rintro ⟨i,ha,hb,he⟩
    exact Finset.mem_image.mpr ⟨i-a,Finset.mem_range.mpr (by omega),by
      rw [Nat.add_sub_of_le ha]; exact he⟩

theorem Shortest.window_card (h : Shortest G x y k f) {a b : ℕ} (hb : a+b ≤ k+1) :
    (window f a b).card = b := by
  unfold window
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro i hi j hj he
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have := h.unique (i := a+i) (j := a+j) (by omega) (by omega) he
  omega

theorem Trace.uncovered (t : Trace F x y k f) (hf : F ≤ Reach G)
    {Q : List (List V)} {D : ℕ} (hc : Cover.Result G D ∅ Q)
    {a b : ℕ} (hb : a+b ≤ k+1) :
    2 * (window f a b \ Cover.pathSet Q).card < D := by
  obtain ⟨xs,p,hm⟩ := t.expand hf
  have hn := hc.covers x xs p
  rw [Finset.empty_union] at hn
  have inc : window f a b \ Cover.pathSet Q ⊆ (fresh (Cover.pathSet Q) (x :: xs)).toFinset := by
    intro z hz
    obtain ⟨hw,hout⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨i,_,hi,he⟩ := mem_window.mp hw
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    exact ⟨he ▸ hm i (by omega),decide_eq_true hout⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2
    (le_trans (Finset.card_le_card inc) (List.toFinset_card_le _))) hn

end
end ShortcutComm
