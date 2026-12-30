import Projection
set_option autoImplicit false
namespace Bridge.Example

/-- Labels and vertices are encoded by naturals. Only 0,...,m have incidences.
Arc j is merged into arc i in reverse block order. Label m is the river. -/
def old (i j m p x y : Nat) : Prop :=
  (p = m ∧ x = 0 ∧ y = m) ∨
  (p < m ∧ p ≠ i ∧ p ≠ j ∧ x = p ∧ y = p+1) ∨
  (p = i ∧ ((x = i ∧ y = i+1) ∨ (x = j ∧ y = j+1) ∨
            (j ≤ x ∧ x ≤ j+1 ∧ i ≤ y ∧ y ≤ i+1)))

def split (m p x y : Nat) : Prop :=
  (p = m ∧ x = 0 ∧ y = m) ∨ (p < m ∧ x = p ∧ y = p+1)

def parent (i j p : Nat) := if p = j then i else p
def prior (i j p q : Nat) : Prop :=
  parent i j p < parent i j q ∨ (parent i j p = parent i j q ∧ p < q)

variable {i j m : Nat}

structure Setup (i j m : Nat) : Prop where
  sep : i+2 ≤ j
  last : j < m

theorem Setup.orders (h : Setup i j m) : Orders (old i j m) := by
  obtain ⟨_,_⟩ := h
  constructor
  · intro p x hx; unfold old at hx; omega
  · intro p x y z xy yz
    rcases xy with h|h|⟨he,h⟩ <;> rcases yz with g|g|⟨ge,g⟩ <;> try omega
    right; right
    exact ⟨he,by omega⟩
  · intro p x y z w xy zw ne
    rcases xy with h|h|⟨he,h⟩ <;> rcases zw with g|g|⟨ge,g⟩ <;> try omega
    · left; left; omega
    · left; right; left; omega
    have X : (x = i ∨ (j ≤ x ∧ x ≤ j+1)) := by omega
    have W : (w = j+1 ∨ (i ≤ w ∧ w ≤ i+1)) := by omega
    rcases X with a|a <;> rcases W with b|b
    · right; right; right; exact ⟨he,.inr (.inr (by omega))⟩
    · left; right; right; exact ⟨he,.inl (by omega)⟩
    · left; right; right; exact ⟨he,.inr (.inl (by omega))⟩
    · left; right; right; exact ⟨he,.inr (.inr (by omega))⟩

theorem Setup.linear (h : Setup i j m) (hi : 0 < i) (sep : i+3 ≤ j) :
    Linear (old i j m) := by
  obtain ⟨_,_⟩ := h
  intro p q x y xy yx
  unfold old at *
  grind

theorem Setup.refine (h : Setup i j m) {A B : Nat → Nat → Prop}
    (ord : ∀ ⦃p q⦄, B p q → parent i j p ≠ parent i j q →
      A (parent i j p) (parent i j q)) :
    Refinement (old i j m) A (split m) B (parent i j) id := by
  obtain ⟨_,_⟩ := h
  refine ⟨?_,ord,?_⟩
  · intro p x y xy
    simp only [id, parent, old]
    unfold split at xy
    split <;> omega
  · intro p q x y z w ne eq xy zw
    simp only [id,parent,old]
    unfold split at xy zw
    unfold parent at eq
    have pairs : (p = j ∧ q = i) ∨ (q = j ∧ p = i) := by
      split at eq <;> split at eq <;> omega
    rcases pairs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [ite_self]
      left; right; right; exact ⟨rfl,.inr (.inr (by omega))⟩
    · simp only [↓reduceIte]
      right; right; right; exact ⟨trivial,.inr (.inr (by omega))⟩

theorem Setup.bad (h : Setup i j m) {B : Nat → Nat → Prop}
    (last : ∀ p, p < m → B p m) : ¬ Free (split m) B (m+1) := by
  obtain ⟨_,_⟩ := h
  intro free
  exact free (r := m) (m := m) (v := id) (e := id) (Nat.le_refl _)
    ⟨⟨by omega,.inl ⟨rfl,rfl,rfl⟩,fun p hp => .inr ⟨hp,rfl,rfl⟩,
      last,fun _ hp => Nat.ne_of_lt hp⟩,
      fun _ _ lt _ => Nat.ne_of_lt lt,fun _ _ lt _ => Nat.ne_of_lt lt⟩

theorem Setup.badOrdered (h : Setup i j m) : ¬ Free (split m) (prior i j) (m+1) := by
  apply h.bad
  intro p hp
  left
  have := h.sep
  have := h.last
  unfold parent
  split <;> split <;> omega

theorem cross {n b : Nat} {v : Nat → Nat} (start : v 0 ≤ b) (stop : b < v n) :
    ∃ t, t < n ∧ v t ≤ b ∧ b < v (t+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : v n ≤ b
    · exact ⟨n,by omega,h,stop⟩
    · obtain ⟨t,ht,rest⟩ := ih (by omega)
      exact ⟨t,by omega,rest⟩

theorem Setup.noRiver (h : Setup i j m) {A : Nat → Nat → Prop} {n : Nat}
    {v e : Nat → Nat} (w : Witness (old i j m) A m n v e) : False := by
  obtain ⟨_,_⟩ := h
  have r := w.river
  unfold old at r
  obtain ⟨s,hs,ls,rs⟩ := cross (v := v) (b := i) (n := n) (by omega) (by omega)
  obtain ⟨t,ht,lt,rt⟩ := cross (v := v) (b := j) (n := n) (by omega) (by omega)
  have se := w.step s hs
  have te := w.step t ht
  have sn := w.diff s hs
  have tn := w.diff t ht
  unfold old at se te
  have x : e s = i ∧ v s = i := by omega
  have y : e t = i ∧ v t = j := by omega
  rcases Nat.lt_trichotomy s t with a|a|a
  · exact w.paths s t a ht (x.1.trans y.1.symm)
  · subst t; omega
  · exact w.paths t s a hs (y.1.trans x.1.symm)

theorem Setup.noBlock (h : Setup i j m) {A : Nat → Nat → Prop} {n : Nat}
    {v e : Nat → Nat} (w : Witness (old i j m) A i n v e)
    : False := by
  obtain ⟨_,_⟩ := h
  have r := w.river
  unfold old at r
  have mono : ∀ t, t ≤ n → v 0 + t ≤ v t := by
    intro t
    induction t with
    | zero => intro _; exact Nat.le_refl _
    | succ t ih =>
      intro ht
      have prev := ih (by omega)
      have step := w.step t ht
      have diff := w.diff t ht
      unfold old at step
      change v 0 + (t+1) ≤ v (t+1)
      omega
  have endpt := mono n (Nat.le_refl _)
  have hs := w.pos
  have first := w.step 0 hs
  change old i j m (e 0) (v 0) (v 1) at first
  have diff := w.diff 0 hs
  have next := mono 1 hs
  have one : n = 1 := by omega
  rw [one] at r
  unfold old at first
  omega

theorem Setup.noSingle (h : Setup i j m) {A : Nat → Nat → Prop} {n p : Nat}
    {v e : Nat → Nat} (w : Witness (old i j m) A p n v e)
    (r : p < m ∧ p ≠ i ∧ p ≠ j ∧ v 0 = p ∧ v n = p+1)
    (away : (0 < i ∧ j+1 < m) ∨ ¬ A m p) : False := by
  obtain ⟨_,_⟩ := h
  obtain ⟨s,hs,ls,rs⟩ := cross (v := v) (b := p) (n := n) (by omega) (by omega)
  have se := w.step s hs
  have sn := w.diff s hs
  have ord := w.prior s hs
  unfold old at se
  have atM : e s = m ∧ v (s+1) = m ∧ v s = 0 := by omega
  rw [atM.1] at ord
  rcases away with ⟨_,_⟩|ha
  · have endpt : s+1 = n := by
      by_cases lt : s+1 < n
      · have nxt := w.step (s+1) lt
        unfold old at nxt
        omega
      · omega
    have start : s = 0 := by
      cases s with
      | zero => rfl
      | succ t =>
        have prev := w.step t (by omega)
        have vz : v (t+1) = 0 := atM.2.2
        unfold old at prev
        omega
    rw [endpt, start] at atM
    omega
  · exact ha ord

theorem Setup.free (h : Setup i j m) {A : Nat → Nat → Prop}
    (away : (0 < i ∧ j+1 < m) ∨ (∀ p, p < m → ¬ A m p)) (k : Nat) :
    Free (old i j m) A k := by
  intro p n v e _ w
  rcases w.river with ⟨eq,_⟩|r|⟨eq,_⟩
  · subst p; exact h.noRiver w
  · apply h.noSingle w r
    exact away.imp_right (fun g => g p r.1)
  · subst p; exact h.noBlock w

theorem fourFree (k : Nat) : Free (old 0 2 3) All k := by
  have h : Setup 0 2 3 := ⟨by omega,by omega⟩
  intro p n v e _ w
  rcases w.river with ⟨eq,_⟩|r|⟨eq,_⟩
  · subst p; exact h.noRiver w
  · have first := w.step 0 w.pos
    have ne := w.diff 0 w.pos
    unfold old at first
    omega
  · subst p; exact h.noBlock w

/-- Every closed chain has a downward step of size at least j-i-1.
The edge 0 → m cannot occur, since 0 has no incoming edge. -/
theorem Setup.gap (h : Setup i j m) (hi : 0 < i) : Gap (old i j m) (j-i-1) := by
  obtain ⟨_,_⟩ := h
  intro d u a p hd steps endpt
  have nonzero : ∀ t, t ≤ d → 0 < u t := by
    intro t ht
    cases t with
    | zero => unfold old at endpt; omega
    | succ t =>
      have e := steps t ht
      unfold old at e
      change 0 < u (t+1)
      omega
  have edge : ∀ p x y, 0 < x → old i j m p x y →
      y = x+1 ∨ y + (j-i) ≤ x+1 := by
    intro q x y hx e; unfold old at e; omega
  have path : ∀ t, t ≤ d → u t = u 0 + t ∨ u t + (j-i) ≤ u 0 + t := by
    intro t
    induction t with
    | zero => exact fun _ => .inl rfl
    | succ t ih =>
      intro ht
      have prev := ih (by omega)
      have step := edge _ _ _ (nonzero t (by omega)) (steps t ht)
      change u (t+1) = u 0 + (t+1) ∨ u (t+1) + (j-i) ≤ u 0 + (t+1)
      omega
  have first := path d (Nat.le_refl _)
  have last := edge _ _ _ (nonzero d (Nat.le_refl _)) endpt
  omega

theorem orderedSharp (c : Nat) (hc : 2 ≤ c) :
    Orders (old 1 (c+2) (c+3)) ∧ Linear (old 1 (c+2) (c+3)) ∧
    Gap (old 1 (c+2) (c+3)) c ∧
    (∀ k, Free (old 1 (c+2) (c+3)) (· < ·) k) ∧
    Refinement (old 1 (c+2) (c+3)) (· < ·) (split (c+3)) (prior 1 (c+2))
      (parent 1 (c+2)) id ∧ ¬ Free (split (c+3)) (prior 1 (c+2)) (c+4) := by
  have h : Setup 1 (c+2) (c+3) := ⟨by omega,by omega⟩
  refine ⟨h.orders,h.linear (by omega) (by omega),?_,h.free (.inr (by
    intro p hp; exact Nat.not_lt.mpr (by omega))),h.refine ?_,h.badOrdered⟩
  · simpa [show c+2-1-1 = c by omega] using h.gap (by omega)
  · intro p q pq ne
    exact pq.resolve_right (fun eq => ne eq.1)

theorem unorderedSharp (c : Nat) (hc : 2 ≤ c) :
    Orders (old 1 (c+2) (c+4)) ∧ Linear (old 1 (c+2) (c+4)) ∧
    Gap (old 1 (c+2) (c+4)) c ∧
    (∀ k, Free (old 1 (c+2) (c+4)) All k) ∧
    Refinement (old 1 (c+2) (c+4)) All (split (c+4)) All
      (parent 1 (c+2)) id ∧ ¬ Free (split (c+4)) All (c+5) := by
  have h : Setup 1 (c+2) (c+4) := ⟨by omega,by omega⟩
  refine ⟨h.orders,h.linear (by omega) (by omega),?_,h.free (.inl (by constructor <;> omega)),
    h.refine (by intros; trivial),h.bad (by intros; trivial)⟩
  simpa [show c+2-1-1 = c by omega] using h.gap (by omega)

theorem fourSharp :
    Orders (old 0 2 3) ∧ (∀ k, Free (old 0 2 3) All k) ∧
    Refinement (old 0 2 3) All (split 3) All (parent 0 2) id ∧
    ¬ Free (split 3) All 4 ∧
    Refinement (old 0 2 3) (· < ·) (split 3) (prior 0 2) (parent 0 2) id ∧
    ¬ Free (split 3) (prior 0 2) 4 := by
  have h : Setup 0 2 3 := ⟨by omega,by omega⟩
  exact ⟨h.orders,fourFree,h.refine (by intros; trivial),h.bad (by intros; trivial),
    h.refine (by intro p q pq ne; exact pq.resolve_right (fun eq => ne eq.1)),h.badOrdered⟩
end Bridge.Example
