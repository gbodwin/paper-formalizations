import OnlineFinal
set_option autoImplicit false
namespace Bridge.Clean.Strong
open Hop
variable {P V Q W : Type} {E : Edge P V} {A : P → P → Prop}
  {F : Edge Q W} {B : Q → Q → Prop} {f : Q → P} {g : W → V}
  {r : P} {m : Nat} {v : Nat → V} {e : Nat → P}

def Blocked (E : Edge P V) (A : P → P → Prop) (r : P) :=
  ∀ ⦃x y⦄, E r x y → Prior E A r x y → False

theorem fromWalk (w : Walk E A r m v e) (safe : Blocked E A r) : False := by
  have reach : ∀ i, i ≤ m → Prior E A r (v 0) (v i) := by
    intro i
    induction i with
    | zero => exact fun _ => .same
    | succ i ih =>
      intro h
      exact .step (ih (by omega)) (w.prior _ h) (w.step _ h)
  exact safe w.river (reach _ (Nat.le_refl _))

theorem walkOfPrior (o : Orders E) (ord : Strict A) {x y : V} (d : E r x y)
    (h : Prior E A r x y) : ∃ m v e, Walk E A r m v e := by
  obtain ⟨m,v,e,a,b,ok⟩ := Hop.sequence h
  refine ⟨m,v,e,?_,by rw [a,b]; exact d, fun _ i => (ok _ i).2,
    fun _ i => (ok _ i).1, fun _ i eq => ord.irr r (eq ▸ (ok _ i).1)⟩
  by_cases hm : m=0
  · rw [hm,a] at b
    subst y
    exact False.elim (o.irr d)
  omega

/-- Adapt Projection.trim to keep the parent of the river even when a
sibling is an arc and even if the input repeats arc labels. -/
theorem trimParent (o : Orders E) (h : Refinement E A F B f g) {t : Q} {u : Nat → W} {a : Nat → Q}
    (w : Walk F B t m u a) : ∃ l, l ≤ m ∧ (∃ v e, Walk E A (f t) l v e) := by
  have river := h.maps w.river
  have finish : ∀ i b, b ≤ i → i ≤ m → E (f t) (g (u b)) (g (u i)) →
      (∀ j, b ≤ j → j < i → f (a j) ≠ f t) → ∃ l, l ≤ m ∧ (∃ v e, Walk E A (f t) l v e) := by
    intro i b hbi him edge clean
    have ne : b ≠ i := by intro eq; subst b; exact o.irr edge
    refine ⟨i-b, by omega, fun j => g (u (b+j)), fun j => f (a (b+j)),
      by omega, ?_, ?_, ?_, ?_⟩
    · simpa [show b + (i-b) = i by omega] using edge
    · exact fun j hj => h.maps (w.step (b+j) (by omega))
    · exact fun j hj => h.order (w.prior (b+j) (by omega)) (clean _ (by omega) (by omega))
    · exact fun j hj => clean _ (by omega) (by omega)
  -- Scan left to right. Start again after a block lying before the river.
  have scan : ∀ i, i ≤ m → (∃ l, l ≤ m ∧ (∃ v e, Walk E A (f t) l v e)) ∨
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

theorem inherited (o : Orders E) (ord : Strict B) (h : Refinement E A F B f g)
    (of' : Orders F) (safe : Separated E A) : Separated F B := by
  intro t x y e p
  obtain ⟨_,_,_,w⟩ := walkOfPrior of' ord e p
  obtain ⟨_,_,_,_,a⟩ := trimParent o h w
  exact fromWalk a (fun {_ _} jump => safe jump)

def SplitFreeAt (E : Edge P V) (A : P → P → Prop) (r : P) :=
  ∀ {Q W : Type} {F : Edge Q W} {B : Q → Q → Prop} {f : Q → P} {g : W → V},
    Strict B → Refinement E A F B f g → ∀ {t m u a},
      f t = r → Witness F B t m u a → False

theorem allSplits (o : Orders E) (safe : Blocked E A r) : SplitFreeAt E A r := by
  intro Q W F B f g _ h t m u a eq w
  obtain ⟨_,_,_,_,v⟩ := trimParent o h w.toWalk
  subst r
  exact fromWalk v safe

/-- Restrict the relation of allowed rivers so shortening preserves the parent. -/
def only (A : P → P → Prop) (r : P) := fun p t => A p t ∧ t=r

theorem shortestAt (w : Walk E A r m v e) :
    ∃ l u a, Walk E (only A r) r l u a ∧ Minimal E (only A r) l := by
  have z : HasWalk E (only A r) m :=
    ⟨r,v,e,w.pos,w.river,w.step,fun i h => ⟨w.prior i h,rfl⟩,w.diff⟩
  obtain ⟨l,_,⟨t,u,a,k⟩,min⟩ := z.shortest
  have eq := (k.prior 0 k.pos).2
  subst t
  exact ⟨l,u,a,k,min⟩

/-- Only displayed two-vertex rows are active. Reverse traversal order
is the physical block order within each parent. -/
def pieces (r : P) (m : Nat) (v : Nat → V) (e : Nat → P) : Edge (P × Nat) V :=
  fun q x y => (q=(r,0) ∧ x=v 0 ∧ y=v m) ∨
    ∃ i, i<m ∧ q=(e i,m-i) ∧ x=v i ∧ y=v (i+1)

theorem pieceWitness (o : Orders E) (w : Walk E (only A r) r m v e)
    (mn : Minimal E (only A r) m) :
    Witness (pieces r m v e) (ordered A) (r,0) m v (fun i => (e i,m-i)) := by
  refine ⟨⟨w.pos,.inl ⟨rfl,rfl,rfl⟩,fun i h => .inr ⟨i,h,rfl,rfl,rfl⟩,
    fun i h => .inl (w.prior i h).1,?_⟩,w.simple o mn,?_⟩
  · intro i h eq
    exact w.diff i h (Prod.mk.inj eq).1
  intro i j a b eq
  have := (Prod.mk.inj eq).2
  omega

theorem pieceRefinement (o : Orders E) (w : Walk E (only A r) r m v e)
    (mn : Minimal E (only A r) m) :
    Refinement E A (pieces r m v e) (ordered A) Prod.fst id := by
  constructor
  · rintro q x y (⟨rfl,rfl,rfl⟩|⟨i,h,rfl,rfl,rfl⟩)
    · exact w.river
    exact w.step i h
  · intro q t le ne
    exact le.elim id (fun h => False.elim (ne h.1))
  rintro q t x y z b ne eq (⟨rfl,rfl,rfl⟩|⟨i,hi,rfl,rfl,rfl⟩)
    (⟨rfl,rfl,rfl⟩|⟨j,hj,rfl,rfl,rfl⟩)
  · exact False.elim (ne rfl)
  · exact False.elim (w.diff j hj eq.symm)
  · exact False.elim (w.diff i hi eq)
  change e i=e j at eq
  have trivialGap : Gap E 0 := by unfold Gap; intros; omega
  rcases Nat.lt_trichotomy i j with a|a|a
  · exact .inr (w.repeatBound o mn trivialGap a hj eq).1
  · subst j; exact False.elim (ne rfl)
  have z := (w.repeatBound o mn trivialGap a hi eq.symm).1
  rw [eq] at z
  exact .inl z

theorem splitAt (o : Orders E) (ord : Strict A) :
    SplitFreeAt E A r ↔ Blocked E A r := by
  refine ⟨?_,allSplits o⟩
  intro test x y edge old
  obtain ⟨_,_,_,w⟩ := walkOfPrior o ord edge old
  obtain ⟨_,_,_,b,mn⟩ := shortestAt w
  exact test ord.lift (pieceRefinement o b mn) rfl (pieceWitness o b mn)

theorem splitIff (o : Orders E) (ord : Strict A) :
    (∀ r, SplitFreeAt E A r) ↔ Separated E A :=
  ⟨fun h {r _ _} d => (splitAt o ord).mp (h r) d,fun s _ => allSplits o (fun {_ _} d => s d)⟩
end Bridge.Clean.Strong
