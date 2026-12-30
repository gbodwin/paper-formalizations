import DistinctPath
set_option autoImplicit false
namespace Bridge.Clean.Time
variable {P V : Type} {E : Edge P V} {A : P → P → Prop} {s : Rows P V}
  {k m : Nat} {t : List (Tile P V)} {i j : Tile P V} {u : Key P}

def join (i j : Tile P V) (u : Key P) :=
  i ≠ j ∧ ((i.l=u ∧ j.l=u) ∨ (i.r=u ∧ j.r=u))

theorem join.rev (h : join i j u) : join j i u :=
  ⟨h.1.symm,h.2.imp And.symm And.symm⟩

theorem Family.connect (b : Family s t) (a : i ∈ t) (c : j ∈ t) (h : join i j u) :
    present s u i.x ∧ present s u j.x ∧ i.x ≠ j.x := by
  rcases h with ⟨ne,⟨l,r⟩|⟨l,r⟩⟩
  · exact ⟨l ▸ (b.ok _ a).1,r ▸ (b.ok _ c).1,fun e => ne (b.sep _ a _ c e (.inl (l.trans r.symm)))⟩
  exact ⟨l ▸ (b.ok _ a).2.1,r ▸ (b.ok _ c).2.1,fun e => ne (b.sep _ a _ c e (.inr (l.trans r.symm)))⟩

def prior (A : P → P → Prop) (u : Key P) (r : P) := ∀ a, has u a → A a r

/-- Only the two key selectors of each edge matter. The ground points
may repeat away from adjacent edges. -/
def Ban (t : List (Tile P V)) (A : P → P → Prop) (k : Nat) :=
  ∀ (m : Nat) (v : Nat → Tile P V) (q : Nat → Key P) (u : Key P) (r : P),
    0 < m → m+1 ≤ k → (∀ i, i ≤ m → v i ∈ t) →
    join (v 0) (v m) u → has u r →
    (∀ i, i < m → join (v i) (v (i+1)) (q i) ∧ prior A (q i) r) →
    (∀ i j, i < j → j < m → apart (q i) (q j)) → False

theorem Family.ban (b : Family s t) (d : Law E A s k) : Ban t A k := by
  intro m v q u r pos lim mem close last edges dis
  obtain ⟨a,c,ne⟩ := b.connect (mem _ (Nat.zero_le _)) (mem _ (Nat.le_refl _)) close
  refine d.noRim (r := r) (q := q) (v := fun i => (v i).x)
    ⟨?_,dis⟩ pos lim (a.get last) (c.get last) ne
  intro i h
  obtain ⟨l,n,x⟩ := b.connect (mem i (by omega)) (mem (i+1) h) (edges i h).1
  exact ⟨l,n,x,(edges i h).2⟩

def covers (A : P → P → Prop) (r : P) (u : Key P) :=
  ∀ a, has u a → a=r ∨ A a r

theorem maxFour (o : Strict A) (a b c d : Key P) :
    ∃ r, (has a r ∨ has b r ∨ has c r ∨ has d r) ∧
      covers A r a ∧ covers A r b ∧ covers A r c ∧ covers A r d := by
  let S := [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2]
  have top : ∀ l : List P, l ≠ [] → ∃ r ∈ l, ∀ x ∈ l, x=r ∨ A x r := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro _
      by_cases z : l=[]
      · subst l; exact ⟨x,by simp,by simp⟩
      obtain ⟨y,m,h⟩ := ih z
      by_cases p : x=y ∨ A x y
      · exact ⟨y,List.mem_cons_of_mem _ m,fun u n => (List.mem_cons.mp n).elim
          (fun e => e.symm ▸ p) (h u)⟩
      have yx := (o.total x y (fun e => p (.inl e))).resolve_left (fun e => p (.inr e))
      refine ⟨x,by simp,?_⟩
      intro u n
      rcases List.mem_cons.mp n with e|e
      · exact .inl e
      exact .inr ((h u e).elim (fun h => h.symm ▸ yx) (fun h => o.trans _ _ _ h yx))
  obtain ⟨r,m,h⟩ := top S (by simp [S])
  refine ⟨r,?_,?_,?_,?_,?_⟩
  · simp [S] at m
    unfold has; grind
  all_goals
    intro x e
    apply h
    simp [S]
    unfold has at e
    grind

theorem before {r : P} {q : Key P} (h : has u r) (p : apart u q) (q' : covers A r q) :
    prior A q r := by
  intro a e
  exact (q' _ e).resolve_left (fun g => p r h (g ▸ e))

theorem Ban.chain (no : Ban t A k) (hk : 4 ≤ k)
    {a b c d : Key P} {r : P} {x y z w : Tile P V}
    (mx : x ∈ t) (my' : y ∈ t) (mz : z ∈ t) (mw : w ∈ t)
    (a' : join x w a) (b' : join x y b) (c' : join y z c) (d' : join z w d)
    (peak : has a r) (p : prior A b r) (q : prior A c r) (l : prior A d r)
    (bc : apart b c) (bd : apart b d) (cd : apart c d) : False := by
  let v := fun i : Nat => if i=0 then x else if i=1 then y else if i=2 then z else w
  let f := fun i : Nat => if i=0 then b else if i=1 then c else d
  refine no 3 v f a r (by decide) hk ?_ a' peak ?_ ?_
  · intro i _; unfold v
    repeat' first | assumption | split
  · intro i h
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact ⟨b',p⟩
    · exact ⟨c',q⟩
    exact ⟨d',l⟩
  intro i j lt le
  unfold f
  repeat' first | assumption | omega | split

theorem Ban.square (no : Ban t A k) (ord : Strict A) (hk : 4 ≤ k)
    {a b c d : Key P} {x y z w : Tile P V}
    (mx : x ∈ t) (my' : y ∈ t) (mz : z ∈ t) (mw : w ∈ t)
    (a' : join x w a) (b' : join x y b) (c' : join y z c) (d' : join z w d)
    (ab : apart a b) (ac : apart a c) (ad : apart a d)
    (bc : apart b c) (bd : apart b d) (cd : apart c d) : False := by
  obtain ⟨r,h,p,q,l,g⟩ := maxFour ord a b c d
  rcases h with e|e|e|e
  · exact no.chain hk mx my' mz mw a' b' c' d' e (before e ab q) (before e ac l) (before e ad g) bc bd cd
  · exact no.chain hk my' mz mw mx b'.rev c' d' a'.rev e
      (before e bc l) (before e bd g) (before e ab.rev p) cd ac.rev ad.rev
  · exact no.chain hk mz mw mx my' c'.rev d' a'.rev b' e
      (before e cd g) (before e ac.rev p) (before e bc.rev q) ad.rev bd.rev ab
  exact no.chain hk mw mx my' mz d'.rev a'.rev b' c' e
    (before e ad.rev p) (before e bd.rev q) (before e cd.rev l) ab ac bc
end Bridge.Clean.Time
