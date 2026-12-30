/-! Projection of bridges through path and node splitting. -/
set_option autoImplicit false
namespace Bridge
variable {P V Q W : Type}

/-- Strict precedence of two incident vertices on a labelled path. -/
abbrev Edge (P V : Type) := P → V → V → Prop

/-- Only properties of simple path orders used in the argument. -/
structure Orders (E : Edge P V) : Prop where
  irr : ∀ {p x}, ¬ E p x x
  trans : ∀ {p x y z}, E p x y → E p y z → E p x z
  compare : ∀ {p x y z w}, E p x y → E p z w → x ≠ w → E p x w ∨ E p w x

def Linear (E : Edge P V) : Prop := ∀ ⦃p q x y⦄, E p x y → E q y x → False

/-- The first argument of A is the arc, the second is the river. -/
abbrev All (_ _ : P) : Prop := True

/-- m is the number of arcs, so the bridge size is m+1. Only indices
0..m of v and 0..m-1 of e have any meaning. -/
structure Walk (E : Edge P V) (A : P → P → Prop) (r : P)
    (m : Nat) (v : Nat → V) (e : Nat → P) : Prop where
  pos : 0 < m
  river : E r (v 0) (v m)
  step : ∀ i, i < m → E (e i) (v i) (v (i+1))
  prior : ∀ i, i < m → A (e i) r
  diff : ∀ i, i < m → e i ≠ r

structure Witness (E : Edge P V) (A : P → P → Prop) (r : P)
    (m : Nat) (v : Nat → V) (e : Nat → P) : Prop extends Walk E A r m v e where
  nodes : ∀ i j, i < j → j ≤ m → v i ≠ v j
  paths : ∀ i j, i < j → j < m → e i ≠ e j

def Free (E : Edge P V) (A : P → P → Prop) (k : Nat) : Prop :=
  ∀ ⦃r m v e⦄, m + 1 ≤ k → Witness E A r m v e → False

/-- A refinement can delete incidences, split vertices and split paths into
disjoint ordered blocks. Distinct parents respect A whenever B allows the pair. -/
structure Refinement (E : Edge P V) (A : P → P → Prop)
    (F : Edge Q W) (B : Q → Q → Prop) (f : Q → P) (g : W → V) : Prop where
  maps : ∀ ⦃q x y⦄, F q x y → E (f q) (g x) (g y)
  order : ∀ ⦃q t⦄, B q t → f q ≠ f t → A (f q) (f t)
  blocks : ∀ ⦃q t x y z w⦄, q ≠ t → f q = f t → F q x y → F t z w →
    E (f t) (g y) (g z) ∨ E (f t) (g w) (g x)

variable {E : Edge P V} {A : P → P → Prop} {F : Edge Q W} {B : Q → Q → Prop}
  {f : Q → P} {g : W → V} {k m : Nat} {r : P} {v : Nat → V} {e : Nat → P}

def HasWalk (E : Edge P V) (A : P → P → Prop) (m : Nat) : Prop :=
  ∃ r v e, Walk E A r m v e

/-- Trim arcs with the same parent as the river, changing the endpoints.
No assumption on how sibling blocks are ordered is needed. -/
theorem Refinement.trim (o : Orders E) (h : Refinement E A F B f g) {t : Q} {u : Nat → W} {a : Nat → Q}
    (w : Witness F B t m u a) : ∃ l, l ≤ m ∧ HasWalk E A l := by
  have river := h.maps w.river
  have finish : ∀ i b, b ≤ i → i ≤ m → E (f t) (g (u b)) (g (u i)) →
      (∀ j, b ≤ j → j < i → f (a j) ≠ f t) → ∃ l, l ≤ m ∧ HasWalk E A l := by
    intro i b hbi him edge clean
    have ne : b ≠ i := by intro eq; subst b; exact o.irr edge
    refine ⟨i-b, by omega, f t, fun j => g (u (b+j)), fun j => f (a (b+j)),
      by omega, ?_, ?_, ?_, ?_⟩
    · simpa [show b + (i-b) = i by omega] using edge
    · exact fun j hj => h.maps (w.step (b+j) (by omega))
    · exact fun j hj => h.order (w.prior (b+j) (by omega)) (clean _ (by omega) (by omega))
    · exact fun j hj => clean _ (by omega) (by omega)
  -- Scan left to right. Start again after a block lying before the river.
  have scan : ∀ i, i ≤ m → (∃ l, l ≤ m ∧ HasWalk E A l) ∨
      ∃ b, b ≤ i ∧ E (f t) (g (u b)) (g (u m)) ∧
        ∀ j, b ≤ j → j < i → f (a j) ≠ f t := by
    intro i
    induction i with
    | zero => exact fun _ => .inr ⟨0, Nat.le_refl _, river, fun j _ hj => by omega⟩
    | succ i ih =>
      intro hi
      rcases ih (by omega) with done | ⟨b,hb,edge,clean⟩
      · exact .inl done
      by_cases he : f (a i) = f t
      · rcases h.blocks (w.diff i hi) he (w.step i hi) w.river with left | right
        · exact .inr ⟨i+1, Nat.le_refl _, o.trans left river, fun j hj hj' => by omega⟩
        · exact .inl (finish i b hb (by omega) (o.trans edge right) clean)
      · right
        refine ⟨b, by omega, edge, ?_⟩
        intro j hj hj'
        by_cases eq : j = i
        · exact eq.symm ▸ he
        · exact clean j hj (by omega)
  rcases scan m (Nat.le_refl _) with done | ⟨b,hb,edge,clean⟩
  · exact done
  exact finish m b hb (Nat.le_refl _) edge clean

def Minimal (E : Edge P V) (A : P → P → Prop) (m : Nat) : Prop :=
  ∀ l, l < m → HasWalk E A l → False

theorem HasWalk.shortest (h : HasWalk E A m) :
    ∃ l, l ≤ m ∧ HasWalk E A l ∧ Minimal E A l := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases shorter : ∃ l, l < m ∧ HasWalk E A l
    · obtain ⟨l,lt,hl⟩ := shorter
      obtain ⟨s,le,hs⟩ := ih l lt hl
      exact ⟨s, by omega, hs⟩
    · exact ⟨m, Nat.le_refl _, h, fun l lt hl => shorter ⟨l,lt,hl⟩⟩

/-- Splice out a positive number of steps, retaining the label at the
right of the gap. -/
theorem Walk.splice (o : Orders E) (w : Walk E A r m v e) (s : Minimal E A m)
    {i j : Nat} (lt : i < j) (le : j ≤ m)
    (last : j = m → v i = v m)
    (jump : j < m → E (e j) (v i) (v (j+1))) : False := by
  let u := fun t => if t ≤ i then v t else v (t + (j-i))
  let a := fun t => if t < i then e t else e (t + (j-i))
  have first : u 0 = v 0 := by simp [u]
  have endpt : u (m - (j-i)) = v m := by
    unfold u
    split
    · rw [show m - (j-i) = i by omega]
      exact last (by omega)
    · rw [show m - (j-i) + (j-i) = m by omega]
  have river : E r (u 0) (u (m - (j-i))) := by rw [first,endpt]; exact w.river
  have pos : 0 < m - (j-i) := by
    by_cases zero : m - (j-i) = 0
    · rw [zero] at river
      exact False.elim (o.irr river)
    · omega
  refine s (m - (j-i)) (by omega) ⟨r,u,a,pos,river,?_,?_,?_⟩
  · intro t ht
    rcases Nat.lt_trichotomy t i with h|h|h
    · simpa [a,u,h,Nat.le_of_lt h, show t+1 ≤ i by omega] using w.step t (by omega)
    · subst t
      simpa [a,u, show ¬ i+1 ≤ i by omega, show i+(j-i) = j by omega, show i+1+(j-i) = j+1 by omega]
        using jump (by omega)
    · simpa [a,u, Nat.not_lt.mpr (Nat.le_of_lt h), Nat.not_le.mpr h,
        show ¬ t+1 ≤ i by omega, show t+1+(j-i) = t+(j-i)+1 by omega]
        using w.step (t+(j-i)) (by omega)
  · intro t ht
    unfold a
    split <;> exact w.prior _ (by omega)
  · intro t ht
    unfold a
    split <;> exact w.diff _ (by omega)

theorem Walk.simple (o : Orders E) (w : Walk E A r m v e) (s : Minimal E A m)
    (i j : Nat) (lt : i < j) (le : j ≤ m) : v i ≠ v j := by
  intro eq
  apply w.splice o s lt le
  · intro h; exact h ▸ eq
  · intro h; rw [eq]; exact w.step j h

/-- A local directed-cycle bound expressed without any acyclicity hypothesis.
The chain has d positive steps followed by one closing step. -/
def Gap (E : Edge P V) (c : Nat) : Prop :=
  ∀ ⦃d : Nat⦄ ⦃u : Nat → V⦄ ⦃a : Nat → P⦄ ⦃p : P⦄, 0 < d →
    (∀ i, i < d → E (a i) (u i) (u (i+1))) → E p (u d) (u 0) → c < d+1

theorem Linear.gap (lin : Linear E) : Gap E 2 := by
  intro d u a p hd hs endpt
  by_cases one : d = 1
  · subst d
    exact False.elim (lin (hs 0 hd) endpt)
  · omega

/-- In a shortest walk, repeated arcs go backwards, enclosing a directed cycle. -/
theorem Walk.repeatBound (o : Orders E) (w : Walk E A r m v e) (s : Minimal E A m)
    {c : Nat} (gap : Gap E c) {i j : Nat} (lt : i < j) (hj : j < m)
    (eq : e i = e j) :
    E (e j) (v (j+1)) (v i) ∧ c < j-i := by
  have left := w.step i (by omega)
  rw [eq] at left
  have right := w.step j hj
  rcases o.compare left right (w.simple o s i (j+1) (by omega) hj) with jump|back
  · exact False.elim (w.splice o s lt (by omega) (by omega) (fun _ => jump))
  refine ⟨back, ?_⟩
  have close := o.trans right (o.trans back left)
  have ne : i+1 ≠ j := by intro he; rw [he] at close; exact o.irr close
  have bound := gap (d := j-(i+1)) (u := fun t => v (i+1+t)) (a := fun t => e (i+1+t))
    (p := e j) (by omega) (fun t ht => w.step _ (by omega))
    (by simpa [show i+1+(j-(i+1)) = j by omega] using close)
  omega

theorem Walk.exterior (lin : Linear E) (w : Walk E A r m v e)
    {i j : Nat} (lt : i < j) (hj : j < m) (back : E (e j) (v (j+1)) (v i)) : j-i+2 ≤ m := by
  by_cases ends : i = 0 ∧ j+1 = m
  · rw [ends.1, ends.2] at back
    exact False.elim (lin back w.river)
  · omega

/-- With just one exterior arc, that arc is the river of a 3-bridge. -/
theorem Walk.exteriorAll (o : Orders E) (lin : Linear E) (free : Free E All k)
    (w : Walk E All r m v e) (s : Minimal E All m) (hk : m+1 ≤ k)
    {i j : Nat} (lt : i < j) (hj : j < m) (back : E (e j) (v (j+1)) (v i)) :
    j-i+3 ≤ m := by
  have lo := w.exterior lin lt hj back
  by_cases tight : j-i+2 = m
  · have close3 : ∀ (p q t : P) (x y z : V), E p x y → E q y z → E t x z →
        p ≠ q → p ≠ t → q ≠ t → False := by
      intro p q t x y z xy yz xz pq pt qt
      let u := fun n : Nat => if n = 0 then x else if n = 1 then y else z
      let a := fun n : Nat => if n = 0 then p else q
      refine free (r := t) (m := 2) (v := u) (e := a) (by omega)
        ⟨⟨by omega,xz,?_,fun _ _ => trivial,?_⟩,?_,?_⟩
      · intro n hn
        rcases (show n = 0 ∨ n = 1 by omega) with h | h <;> subst n
        · exact xy
        · exact yz
      · intro n _
        unfold a
        split <;> assumption
      · have dist : ∀ {p : P} {x y : V}, E p x y → x ≠ y := by
          intro a b c h eq; subst c; exact o.irr h
        intro b c h hc
        unfold u
        repeat' first | omega | exact dist xy | exact dist yz | exact dist xz | split
      · intro b c h hc
        rw [show b = 0 by omega, show c = 1 by omega]; exact pq
    by_cases zero : i = 0
    · subst i
      have last : j+2 = m := by omega
      have tail := w.step (j+1) (by omega)
      rw [last] at tail
      have neq : e j ≠ e (j+1) := by
        intro he
        have bound := (w.repeatBound o s lin.gap (by omega) (by omega) he).2
        omega
      exact False.elim (close3 _ _ _ _ _ _ back w.river tail (w.diff j hj) neq
        (w.diff (j+1) (by omega)).symm)
    · rw [show i = 1 by omega, show j+1 = m by omega] at back
      have neq : e j ≠ e 0 := by
        intro he
        have rev := (w.repeatBound o s lin.gap (by omega) hj he.symm).1
        rw [show j+1 = m by omega] at rev
        exact lin rev w.river
      exact False.elim (close3 _ _ _ _ _ _ w.river back (w.step 0 w.pos)
        (w.diff j hj).symm (w.diff 0 w.pos).symm neq)
  · omega

/-- Generic ordered projection. Use A and B given by the strict label orders.
The argument permits arbitrary relations, including the unordered relation. -/
theorem Refinement.project (o : Orders E) (h : Refinement E A F B f g)
    (free : Free E A k) {c : Nat} (gap : Gap E c)
    (cut : k ≤ c+2 ∨ (Linear E ∧ k ≤ c+3)) : Free F B k := by
  intro t n u a hk w
  obtain ⟨l,hl,walk⟩ := h.trim o w
  obtain ⟨m,hm,⟨r,v,e,z⟩,s⟩ := walk.shortest
  refine free (by omega : m+1 ≤ k) ⟨z, z.simple o s, ?_⟩
  intro i j lt hj eq
  obtain ⟨back,bound⟩ := z.repeatBound o s gap lt hj eq
  rcases cut with short | ⟨lin,long⟩
  · omega
  · have extra := z.exterior lin lt hj back
    omega

/-- Unordered projection improves the threshold by one more. -/
theorem Refinement.projectAll (o : Orders E) (h : Refinement E All F B f g)
    (free : Free E All k) {c : Nat} (gap : Gap E c) (lin : Linear E)
    (cut : k ≤ c+4) : Free F B k := by
  intro t n u a hk w
  obtain ⟨l,hl,walk⟩ := h.trim o w
  obtain ⟨m,hm,⟨r,v,e,z⟩,s⟩ := walk.shortest
  refine free (by omega : m+1 ≤ k) ⟨z, z.simple o s, ?_⟩
  intro i j lt hj eq
  obtain ⟨back,bound⟩ := z.repeatBound o s gap lt hj eq
  have extra := z.exteriorAll o lin free s (by omega) lt hj back
  omega

theorem Refinement.cutThree (o : Orders E) (h : Refinement E A F B f g)
    (free : Free E A k) (cut : k ≤ 3) : Free F B k :=
  h.project o free (c := 1) (by intro d _ _ _ hd _ _; omega) (.inl cut)

theorem Refinement.cutFive (o : Orders E) (h : Refinement E A F B f g)
    (free : Free E A k) (lin : Linear E) (cut : k ≤ 5) : Free F B k :=
  h.project o free lin.gap (.inr ⟨lin,cut⟩)

theorem Refinement.cutSix (o : Orders E) (h : Refinement E All F B f g)
    (free : Free E All k) (lin : Linear E) (cut : k ≤ 6) : Free F B k :=
  h.projectAll o free lin.gap lin cut

/-- Arbitrary finite cutoff, hence also infinite girth, under a rank. -/
theorem Refinement.ranked (o : Orders E) (h : Refinement E A F B f g)
    (free : Free E A k) (rank : V → Nat)
    (inc : ∀ ⦃p x y⦄, E p x y → rank x < rank y) : Free F B k := by
  apply h.project o free (c := k) _ (.inl (by omega))
  intro d u a p _ steps back
  have mono : ∀ i, i ≤ d → rank (u 0) ≤ rank (u i) := by
    intro i
    induction i with
    | zero => exact fun _ => Nat.le_refl _
    | succ i ih =>
      intro hi
      exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (inc (steps i hi)))
  exact False.elim (Nat.not_lt.mpr (mono d (Nat.le_refl _)) (inc back))
end Bridge
