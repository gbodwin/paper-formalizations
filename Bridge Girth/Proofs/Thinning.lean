import Projection
set_option autoImplicit false
namespace Bridge
variable {P V : Type} {E : Edge P V}

/-- Incidence includes singleton paths, invisible to the precedence relation. -/
structure System (E : Edge P V) (I : P → V → Prop) : Prop where
  irr : ∀ {p x}, ¬ E p x x
  trans : ∀ {p x y z}, E p x y → E p y z → E p x z
  support : ∀ {p x y}, E p x y → I p x ∧ I p y
  total : ∀ {p x y}, I p x → I p y → x ≠ y → E p x y ∨ E p y x

variable {I : P → V → Prop} {k : Nat}

theorem System.orders (h : System E I) : Orders E :=
  ⟨h.irr,h.trans,fun a b => h.total (h.support a).1 (h.support b).2⟩

/-- Per-vertex greedy selection, processing path labels in rank order.
Only the earlier path's incidence at x must survive to justify a deletion. -/
def keep (E : Edge P V) (rank : P → Nat) (p : P) (x : V) : Prop :=
  ∀ q, rank q < rank p → (∃ y, E p x y ∧ E q y x) → ¬ keep E rank q x
termination_by rank p

def restrict (E : Edge P V) (K : P → V → Prop) : Edge P V :=
  fun p x y => E p x y ∧ K p x ∧ K p y

theorem System.restrictTo (h : System E I) (K : P → V → Prop) :
    System (restrict E K) (fun p x => I p x ∧ K p x) := by
  refine ⟨fun a => h.irr a.1,fun a b => ⟨h.trans a.1 b.1,a.2.1,b.2.2⟩,
    fun a => ⟨⟨(h.support a.1).1,a.2.1⟩,⟨(h.support a.1).2,a.2.2⟩⟩,?_⟩
  intro p x y a b ne
  exact (h.total a.1 b.1 ne).imp (fun c => ⟨c,a.2,b.2⟩) (fun c => ⟨c,b.2,a.2⟩)

theorem Free.restrictTo {A : P → P → Prop} (h : Free E A k) (K : P → V → Prop) :
    Free (restrict E K) A k := by
  intro r n v e le w
  exact h le (r := r) (v := v) (e := e)
    ⟨⟨w.pos,w.river.1,fun i hi => (w.step i hi).1,w.prior,w.diff⟩,w.nodes,w.paths⟩

variable {rank : P → Nat}
theorem System.linearKeep (h : System E I)
    (inj : ∀ ⦃p q⦄, rank p = rank q → p = q) : Linear (restrict E (keep E rank)) := by
  intro p q x y a b
  rcases Nat.lt_trichotomy (rank p) (rank q) with lt|eq|lt
  · have seen := b.2.1
    rw [keep] at seen
    exact seen p lt ⟨x,b.1,a.1⟩ a.2.2
  · have := inj eq; subst q; exact h.irr (h.trans a.1 b.1)
  · have seen := a.2.1
    rw [keep] at seen
    exact seen q lt ⟨y,a.1,b.1⟩ b.2.2

theorem System.uniqueMark (h : System E I) (free : Free E All k) (hk : 3 ≤ k)
    {p q t : P} {x y z : V} (pq : p ≠ q) (tq : t ≠ q)
    (a : E p x y) (b : E q y x) (c : E t x z) (d : E q z x) : p = t := by
  by_cases eq : p = t
  · exact eq
  exfalso
  have ne : ∀ {r : P} {u v : V}, E r u v → u ≠ v := by
    intro r u v e he; subst v; exact h.irr e
  by_cases same : y = z
  · subst z
    let v := fun n : Nat => if n = 0 then x else y
    refine free (r := t) (v := v) (e := fun _ => p) (m := 1) (by omega)
      ⟨⟨by omega,c,?_,fun _ _ => trivial,fun _ _ => eq⟩,?_,?_⟩
    · intro i hi; rw [show i = 0 by omega]; exact a
    · intro i j lt le; rw [show i = 0 by omega,show j = 1 by omega]; exact ne a
    · intro i j lt le; omega
  have tri : ∀ {r s : P} {u v : V}, r ≠ q → s ≠ q → r ≠ s →
      E r x u → E q u v → E s x v → False := by
    intro r s u v rq sq rs xu uv xv
    let f := fun i : Nat => if i = 0 then x else if i = 1 then u else v
    let e := fun i : Nat => if i = 0 then r else q
    refine free (r := s) (v := f) (e := e) (m := 2) hk
      ⟨⟨by omega,xv,?_,fun _ _ => trivial,?_⟩,?_,?_⟩
    · intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with hi|hi <;> subst i
      · exact xu
      · exact uv
    · intro i _; unfold e; split
      · exact rs
      · exact sq.symm
    · intro i j lt le
      unfold f
      repeat' first | omega | exact ne xu | exact ne uv | exact ne xv | split
    · intro i j lt le
      rw [show i = 0 by omega,show j = 1 by omega]
      exact rq
  rcases h.total (h.support b).1 (h.support d).1 same with yz|zy
  · exact tri pq tq eq a yz c
  · exact tri tq pq (Ne.symm eq) c zy a

/-- Each incidence can be assigned a retained incidence at the same vertex,
using disjoint slots for the retained label itself and for one deleted label. -/
def Half (I K : P → V → Prop) : Prop :=
  ∀ x, ∃ pay : P → P × Bool,
    (∀ p, I p x → I (pay p).1 x ∧ K (pay p).1 x) ∧
    (∀ p q, pay p = pay q → p = q)

theorem System.halfKeep (h : System E I) (free : Free E All k) (hk : 3 ≤ k)
    (rank : P → Nat) : Half I (keep E rank) := by
  classical
  intro x
  have existsPay : ∀ p, ∃ q, (keep E rank p x ∧ p = q) ∨
      (p ≠ q ∧ keep E rank q x ∧ ∃ y, E p x y ∧ E q y x) := by
    intro p
    by_cases kp : keep E rank p x
    · exact ⟨p,.inl ⟨kp,rfl⟩⟩
    rw [keep] at kp
    apply Classical.byContradiction
    intro bad
    apply kp
    intro q lt hit kq
    exact bad ⟨q,.inr ⟨(by intro he; subst q; omega),kq,hit⟩⟩
  let f := fun p => Classical.choose (existsPay p)
  have spec := fun p => Classical.choose_spec (existsPay p)
  refine ⟨fun p => (f p,decide (p = f p)),?_,?_⟩
  · intro p hp
    change I (f p) x ∧ keep E rank (f p) x
    rcases spec p with ⟨a,b⟩|⟨_,kp,y,_,b⟩
    · change p = f p at b; rw [← b]; exact ⟨hp,a⟩
    · exact ⟨(h.support b).2,kp⟩
  · intro p q same
    have feq : f p = f q := congrArg Prod.fst same
    have flag : decide (p = f p) = decide (q = f q) := congrArg Prod.snd same
    have both : p = f p ↔ q = f q := by simpa using flag
    by_cases left : p = f p
    · exact left.trans (feq.trans (both.mp left).symm)
    obtain ⟨np,_,y,a,b⟩ := (spec p).resolve_left (fun z => left z.2)
    obtain ⟨nq,_,z,c,d⟩ := (spec q).resolve_left (fun z => left (both.mpr z.2))
    change E (f p) y x at b
    change p ≠ f p at np
    rw [feq] at b np
    exact h.uniqueMark free hk np nq a b c d

/-- Up to cutoff six, remove 2-cycles at a factor of two, then allow any
sequence of block/node splittings and deletions encoded in a refinement. -/
theorem System.thinAndProject (h : System E I) (free : Free E All k)
    (lo : 3 ≤ k) (hi : k ≤ 6) (rank : P → Nat)
    (inj : ∀ ⦃p q⦄, rank p = rank q → p = q) :
    ∃ K, Half I K ∧ System (restrict E K) (fun p x => I p x ∧ K p x) ∧
      Linear (restrict E K) ∧ ∀ {Q W : Type} {F : Edge Q W} {f : Q → P} {g : W → V},
      Refinement (restrict E K) All F All f g → Free F All k := by
  refine ⟨keep E rank,h.halfKeep free lo rank,h.restrictTo _,h.linearKeep inj,?_⟩
  intro Q W F f g ref
  exact ref.cutSix (h.restrictTo _).orders (free.restrictTo _) (h.linearKeep inj) hi
end Bridge
