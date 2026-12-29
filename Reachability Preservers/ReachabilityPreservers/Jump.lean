import ReachabilityPreservers.Dynamic

namespace ReachabilityPreservers.Jump
variable {α : Type*}

/-- The suffix after a label is independent of which chain contains it.
Lists denote persistent stack pointers. -/
def Valid (parent : α → List α) (x : List α) : Prop :=
  ∀ (l : List α) a t, x = l ++ a :: t → t = parent a

variable {p : α → List α} {x y : List α}

theorem empty (p : α → List α) : Valid p [] := by
  intro l a t e
  have := congrArg List.length e
  simp at this

theorem push {a : α} (vx : Valid p x) (tail : x = p a) : Valid p (a :: x) := by
  intro l b t eq
  cases l with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    exact tail
  | cons h l => exact vx l b t (List.cons.inj eq).2

theorem Valid.drop (vx : Valid p x) (k : ℕ) : Valid p (x.drop k) := by
  intro l a t eq
  apply vx (x.take k ++ l)
  rw [List.append_assoc,← eq,List.take_append_drop]

theorem Valid.head (vx : Valid p x) (vy : Valid p y) (eq : x.head? = y.head?) : x = y := by
  cases x <;> cases y <;> simp only [List.head?_cons,List.head?_nil,Option.some.injEq] at eq
  · rfl
  · contradiction
  · contradiction
  subst eq
  exact congrArg _ ((vx [] _ _ rfl).trans (vy [] _ _ rfl).symm)

theorem drop_after (u v : List α) {i : ℕ} (h : u.length ≤ i) :
    (u ++ v).drop i = v.drop (i-u.length) := by
  symm
  conv => lhs
          rw [← List.drop_left (l₂ := v) (l₁ := u)]
  rw [List.drop_drop,Nat.add_sub_of_le h]

theorem skip (vx : Valid p x) (vy : Valid p y) (size : x.length = y.length)
    {k : ℕ} (neq : x.drop k ≠ y.drop k) {a : α} (hx : a ∈ x) (hy : a ∈ y) :
    a ∈ x.drop k := by
  obtain ⟨u,t,rfl⟩ := List.mem_iff_append.mp hx
  obtain ⟨v,w,rfl⟩ := List.mem_iff_append.mp hy
  have e := (vx u a t rfl).trans (vy v a w rfl).symm
  subst w
  simp only [List.length_append,List.length_cons] at size
  have uv : u.length = v.length := by omega
  by_cases h : k ≤ u.length
  · rw [List.drop_append_of_le_length h]
    simp
  exfalso
  apply neq
  rw [drop_after _ _ (by omega), drop_after v _ (by omega),uv]

theorem align (vx : Valid p x) (vy : Valid p y) {a : α} (hx : a ∈ x) (hy : a ∈ y) :
    a ∈ x.drop (x.length-y.length) := by
  obtain ⟨u,t,rfl⟩ := List.mem_iff_append.mp hx
  obtain ⟨v,w,rfl⟩ := List.mem_iff_append.mp hy
  have e := (vx u a t rfl).trans (vy v a w rfl).symm
  subst w
  have h : (u ++ a :: t).length - (v ++ a :: t).length ≤ u.length := by
    simp only [List.length_append,List.length_cons]; omega
  rw [List.drop_append_of_le_length h]
  simp

/-- Binary lift by a general offset using powers-of-two table entries. -/
def liftBy : ℕ → ℕ → List α → List α
  | 0, _, z => z
  | b+1, i, z => if 2^b ≤ i then liftBy b (i-2^b) (z.drop (2^b)) else liftBy b i z

theorem liftBy_eq (b i : ℕ) (z : List α) (hi : i < 2^b) : liftBy b i z = z.drop i := by
  induction b generalizing i z with
  | zero =>
    rw [pow_zero] at hi
    simp [show i = 0 by omega,liftBy]
  | succ b ih =>
    rw [pow_succ] at hi
    rw [liftBy]
    split
    · rw [ih _ _ (by omega),List.drop_drop,Nat.add_sub_of_le (by omega)]
    · rw [ih _ _ (by omega)]

variable [DecidableEq α]

/-- Aligned pointers to different chains, known equal after 2^b upward steps. -/
def converge : ℕ → List α → List α → List α
  | 0, u, _ => u.drop 1
  | b+1, u, v =>
    let a := u.drop (2^b)
    let c := v.drop (2^b)
    if a.head? = c.head? then converge b u v else converge b a c

def Inter (p : α → List α) (x y z : List α) : Prop :=
  Valid p z ∧ z.length ≤ x.length ∧ ∀ a, a ∈ z ↔ a ∈ x ∧ a ∈ y

theorem converge_spec (vx : Valid p x) (vy : Valid p y) (size : x.length = y.length)
    (b : ℕ) (ne : x ≠ y) (eq : x.drop (2^b) = y.drop (2^b)) :
    Inter p x y (converge b x y) := by
  induction b generalizing x y with
  | zero =>
    rw [converge]
    rw [pow_zero] at eq
    refine ⟨vx.drop _,by simp,fun a => ⟨fun h => ⟨List.mem_of_mem_drop h,
      List.mem_of_mem_drop (eq ▸ h : a ∈ y.drop 1)⟩,fun h => ?_⟩⟩
    cases x with
    | nil => simp at h
    | cons c u =>
      rcases List.mem_cons.mp h.1 with rfl|r
      · obtain ⟨t,w,ew⟩ := List.mem_iff_append.mp h.2
        have e := (vx [] a u rfl).trans (vy t a w ew).symm
        subst w
        rw [ew,List.length_append] at size
        have : t = [] := List.length_eq_zero_iff.mp (by omega)
        exact (ne (by rw [ew,this]; rfl)).elim
      · exact r
  | succ b ih =>
    rw [converge]
    split
    next h => exact ih vx vy size ne ((vx.drop _).head (vy.drop _) h)
    next h =>
      have z : x.drop (2^b) ≠ y.drop (2^b) := fun e => h (congrArg List.head? e)
      rw [pow_succ,Nat.mul_two] at eq
      obtain ⟨v,l,m⟩ := ih (vx.drop _) (vy.drop _) (by simp [size]) z
        (by rw [List.drop_drop,List.drop_drop]; exact eq)
      refine ⟨v,l.trans (by simp),fun a => (m a).trans ⟨fun w =>
        ⟨List.mem_of_mem_drop w.1,List.mem_of_mem_drop w.2⟩,fun w => ?_⟩⟩
      exact ⟨skip vx vy size z w.1 w.2,skip vy vx size.symm (Ne.symm z) w.2 w.1⟩

def meet (b : ℕ) (x y : List α) : List α :=
  let a := liftBy b (x.length-y.length) x
  let c := liftBy b (y.length-x.length) y
  if a.head? = c.head? then a else converge b a c

omit [DecidableEq α] in
theorem meet_same (vx : Valid p x) : Inter p x x x := ⟨vx,le_rfl,fun _ => by simp⟩

theorem meet_spec (vx : Valid p x) (vy : Valid p y) (b : ℕ)
    (hx : x.length < 2^b) (hy : y.length < 2^b) : Inter p x y (meet b x y) := by
  unfold meet
  rw [liftBy_eq _ _ _ (by omega),liftBy_eq _ _ _ (by omega)]
  let u := x.drop (x.length-y.length)
  let v := y.drop (y.length-x.length)
  have a : Valid p u := vx.drop _
  have c : Valid p v := vy.drop _
  have size : u.length = v.length := by simp only [u,v,List.length_drop]; omega
  have left : u.length ≤ x.length := by simp [u]
  have h : Inter p u v (if u.head? = v.head? then u else converge b u v) := by
    split
    next e => rw [← a.head c e]; exact meet_same a
    next e =>
      exact converge_spec a c size b (fun eq => e (congrArg List.head? eq))
        (by rw [List.drop_eq_nil_of_le (left.trans hx.le),List.drop_eq_nil_of_le (size ▸ left.trans hx.le)])
  exact ⟨h.1,h.2.1.trans left,fun z => (h.2.2 z).trans
    ⟨fun w => ⟨List.mem_of_mem_drop w.1,List.mem_of_mem_drop w.2⟩,
      fun w => ⟨align vx vy w.1 w.2,align vy vx w.2 w.1⟩⟩⟩

end ReachabilityPreservers.Jump
