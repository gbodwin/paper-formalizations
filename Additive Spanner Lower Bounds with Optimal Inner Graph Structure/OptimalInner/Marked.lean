import OptimalInner.Reduced

/-! An occurrence of a specified crossing survives reduction or two full
subdivisions are saved. Inner segments on either side may be arbitrary. -/
namespace OptimalInner.Pipe
variable {V : Type} {B : Bundle V} {R M : V → V → Prop}
variable {x y z u v : V} {m l n k : ℕ}

inductive Mark (B : Bundle V) (R M : V → V → Prop) : V → V → ℕ → ℕ → ℕ → Prop
  | here {x u v y : V} {k m l n : ℕ} : Travel R x u k → Cross B u v → M u v → Plan B R v y m l n →
      (0 < m → 0 < l) → Mark B R M x y (m+1) k (k+B.ψ+n)
  | later {x u v y : V} {k m l n : ℕ} : Travel R x u k → Cross B u v → Mark B R M v y m l n →
      (0 < m → 0 < l) → Mark B R M x y (m+1) k (k+B.ψ+n)

theorem Mark.forget (h : Mark B R M x z m l n) : Plan B R x z m l n := by
  induction h with
  | here w e _ p pos => exact .move w e p pos
  | later w e _ pos ih => exact .move w e ih pos

theorem add_section (w : Travel R x u k) (e : Cross B u v)
    (s : Sections B R v z m l n) (pos : 0 < m → 0 < l)
    (hit : M u v ∨ ∃ i < m, M (s.leave i) (s.enter (i+1))) :
    ∃ t : Sections B R x z (m+1) k (k+B.ψ+n), ∃ i < m+1, M (t.leave i) (t.enter (i+1)) := by
  refine ⟨⟨fun i => Nat.casesOn i x s.enter,fun i => Nat.casesOn i u s.leave,
    fun i => Nat.casesOn i k s.price,rfl,s.last,rfl,?_,?_,?_,?_⟩,?_⟩
  · rintro (_|i) hi
    · exact w
    · exact s.inner i (by omega)
  · rintro (_|i) hi
    · rw [← s.first] at e
      exact e
    · exact s.cross i (by omega)
  · rintro (_|i) hp hi
    · omega
    · change 0 < s.price i
      by_cases h : i = 0
      · rw [h,s.initial]; exact pos (by omega)
      · exact s.positive i (by omega) (by omega)
  · rw [Finset.sum_range_succ',Nat.mul_succ]
    change B.ψ*m+B.ψ+((∑ i ∈ Finset.range (m+1),s.price i)+k) = _
    have := s.length
    omega
  · rcases hit with a | ⟨i,hi,b⟩
    · exact ⟨0,by omega,show M u (s.enter 0) by rw [s.first]; exact a⟩
    · exact ⟨i+1,by omega,b⟩


theorem Mark.sections (h : Mark B R M x z m l n) :
    ∃ s : Sections B R x z m l n, ∃ i < m, M (s.leave i) (s.enter (i+1)) := by
  induction h with
  | here w e hit p pos =>
    obtain ⟨s⟩ := pack p
    exact add_section w e s pos (Or.inl hit)
  | later w e _ pos ih =>
    obtain ⟨s,hit⟩ := ih
    exact add_section w e s pos (Or.inr hit)

def Account (B : Bundle V) (R M : V → V → Prop) (z x : V) (n : ℕ) :=
  (∃ m k r, r ≤ n ∧ Mark B R M x z m k r) ∨
  (∃ m k r, r+2*B.ψ ≤ n ∧ Plan B R x z m k r)

theorem mark_inner (e : R x y) (h : Account B R M z y n) : Account B R M z x (n+1) := by
  rcases h with ⟨m,i,r,le,p⟩ | ⟨m,i,r,le,p⟩
  · left
    cases p with
    | here w c a t pos => exact ⟨_,_,_,by omega,.here (Travel.prepend e w) c a t pos⟩
    | later w c t pos => exact ⟨_,_,_,by omega,.later (Travel.prepend e w) c t pos⟩
  · obtain ⟨b,j,q,bound,t⟩ := prepend_inner e (show Can B R z y r from ⟨_,_,_,le_rfl,p⟩)
    exact Or.inr ⟨b,j,q,by omega,t⟩

theorem refund (single : Single B) (e : Cross B x y) (p : Plan B R y z m k n)
    (fail : ¬ (0 < m → 0 < k)) : Account B R M z x (n+B.ψ) := by
  have hn : 0 < m := by by_contra bad; exact fail (fun a => (bad a).elim)
  have hk : k = 0 := by omega
  subst k
  cases p with
  | stop => omega
  | move w c t _ =>
    obtain ⟨π,rfl,rfl,-⟩ := w
    obtain rfl := single _ _ _ e c
    exact Or.inr ⟨_,_,_,by omega,t⟩

theorem Account.mono (h : Account B R M z x n) (le : n ≤ k) : Account B R M z x k := by
  rcases h with ⟨m,i,r,a,p⟩ | ⟨m,i,r,a,p⟩
  · exact Or.inl ⟨m,i,r,a.trans le,p⟩
  · exact Or.inr ⟨m,i,r,a.trans le,p⟩

theorem mark_cross (single : Single B) (e : Cross B x y) (h : Account B R M z y n) :
    Account B R M z x (n+B.ψ) := by
  rcases h with ⟨m,i,r,le,p⟩ | ⟨m,i,r,le,p⟩
  · by_cases ok : 0 < m → 0 < i
    · exact Or.inl ⟨_,_,_,by omega,.later (Travel.stay _ _) e p ok⟩
    exact (refund single e p.forget ok).mono (by omega)
  · obtain ⟨b,j,q,bound,t⟩ :=
      prepend_cross single e (show Can B R z y r from ⟨_,_,_,le_rfl,p⟩)
    exact Or.inr ⟨b,j,q,by omega,t⟩

theorem marked_reduction (single : Single B) (sym : ∀ u v, R u v → R v u)
    (pre : Travel (B.Edge R) (.inl x) (.inl u) k)
    (e : Cross B u v) (hit : M u v)
    (post : Travel (B.Edge R) (.inl v) (.inl z) n) :
    Account B R M z x (k+B.ψ+n) := by
  obtain ⟨m,i,r,le,p⟩ := reduce single sym post
  have start : Account B R M z u (n+B.ψ) := by
    by_cases ok : 0 < m → 0 < i
    · exact Or.inl ⟨_,_,_,by omega,.here (Travel.stay _ _) e hit p ok⟩
    exact (refund single e p ok).mono (by omega)
  let P := fun a j => Account B R M z a (n+B.ψ+j)
  have cl : B.Closed P := by
    constructor
    · intro a i j h t
      exact Account.mono t (Nat.add_le_add_left h _)
    · intro a ha j t
      unfold P at *
      rw [← Nat.add_assoc]
      exact mark_cross single ⟨a,ha,Or.inr ⟨rfl,rfl⟩⟩ t
    · intro a ha j t
      unfold P at *
      rw [← Nat.add_assoc]
      exact mark_cross single ⟨a,ha,Or.inl ⟨rfl,rfl⟩⟩ t
  have rev : ∀ u v, B.Edge R u v → B.Edge R v u := by
    rintro a b (h | ⟨l,r,rfl,rfl,w⟩)
    · exact Or.inl (B.link_symm h)
    · exact Or.inr ⟨r,l,rfl,rfl,sym _ _ w⟩
  have result : P x k := B.contract P cl (fun a b w _ => mark_inner (sym a b w))
    (Travel.reverse rev pre) start
  exact Account.mono result (by omega)

end OptimalInner.Pipe
