import Switch.Jump
namespace VeryFaulty.Unit.Switch
open Finset
open scoped Classical
variable {V I J R : Type} {k b L g l : ℕ}
    {X : I → V} {Y : J → V} {x : R → I} {y : R → J}
    {G : Edges V} {O : R → Edges V}

/-- A shortest route per demand. In coordinate r every other
route is 1-Lipschitz. Its own endpoints have excess g. -/
structure Routes (X : I → V) (Y : J → V) (x : R → I) (y : R → J)
    (L g : ℕ) where
  H : R → Edges V
  φ : R → V → ℕ
  walk : ∀ r, Walk (H r) one (X (x r)) (Y (y r)) L
  lo : ∀ r, φ r (X (x r)) = 0
  hi : ∀ r, φ r (Y (y r)) = L+g
  lip : ∀ r s, s ≠ r → Feasible (H r) one (φ s)
  sep : ∀ r s v d e, Walk (H r) one (X (x r)) v d →
      Walk (H s) one v (Y (y s)) e → L ≤ d+e

theorem routes (h : Code (pruning G O) X Y x y L g) :
    Nonempty (Routes X Y x y L g) := by
  let H := fun r => pruning G O (fun i => decide (i = r))
  let K := fun s => pruning G O (fun i => decide (i ≠ s))
  have take (r s) (ne : s ≠ r) : H r ⊆ K s := by
    intro e he
    obtain ⟨a,c⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨a,fun i b => decide_eq_true (by
      obtain rfl := of_decide_eq_true (c i b); exact Ne.symm ne)⟩
  have allIn (r) : H r ⊆ pruning G O (fun _ => true) := by
    intro e he
    exact mem_filter.mpr ⟨(mem_filter.mp he).1,fun _ _ => rfl⟩
  have pot (s) : ∃ φ, Feasible (K s) one φ ∧ φ (X (x s)) = 0 ∧ φ (Y (y s)) = L+g := by
    obtain ⟨f,p,z,a,_⟩ := core_potential (h.sep (fun i => decide (i ≠ s))) (x s) (y s)
      (h.no _ s (by simp))
    exact ⟨f,p,z,a⟩
  choose φ spec using pot
  exact ⟨⟨H,φ,fun r => h.yes _ r (by simp),fun s => (spec s).2.1,fun s => (spec s).2.2,
    fun r s ne _ _ e => (spec s).1 (take r s ne e),
    fun r s _ _ _ a c => h.sep _ _ _ _ ((a.mono (allIn r)).append (c.mono (allIn s)))⟩⟩

variable (D : Routes X Y x y L g)
def Middle (r : R) (v : V) (d : ℕ) :=
  Walk (D.H r) one (X (x r)) v d ∧
  (∃ e, d+e = L ∧ Walk (D.H r) one v (Y (y r)) e) ∧
  d < D.φ r v ∧ D.φ r v < d+g

def Induced (x : R → I) (y : R → J) (A : Finset R) :=
  ∀ r ∈ A, ∀ s ∈ A, ∀ t, x t = x r → y t = y s → r = s

theorem depth {r s : R} {v : V} {d e : ℕ} (a : Middle D r v d) (c : Middle D s v e) :
    d = e := by
  obtain ⟨u,hu,z⟩ := a.2.1
  obtain ⟨w,hw,p⟩ := c.2.1
  have := D.sep _ _ _ _ _ a.1 p
  have := D.sep _ _ _ _ _ c.1 z
  omega

theorem switch {r s : R} {v : V} {d e : ℕ} (a : Middle D r v d) (c : Middle D s v e)
    (t : R) (left : x t = x r) (right : y t = y s) : r = s := by
  obtain rfl := depth D a c
  obtain ⟨w,hw,p⟩ := c.2.1
  have low (ne : t ≠ r) : D.φ t v ≤ d := by
    have h := potential (D.lip r t ne) a.1
    rw [← left,D.lo] at h; omega
  have high (ne : t ≠ s) : d+g ≤ D.φ t v := by
    have h := potential (D.lip s t ne) p
    rw [← right,D.hi] at h; omega
  by_contra ne
  by_cases eq : t = r
  · subst t; exact a.2.2.2.not_ge (high ne)
  by_cases eq' : t = s
  · subst t; exact c.2.2.1.not_ge (low eq)
  have := low eq
  have := high eq'
  have := a.2.2
  omega

def Large (k : ℕ) (r : R) := ∃ u v, Jump D.φ k r u v

theorem crossing {r : R} (small : ¬Large D k r) {a : ℕ} (ha : 0 < a)
    {v : V} {d : ℕ} (p : Walk (D.H r) one (X (x r)) v d)
    (endAt : d+a ≤ D.φ r v) :
    ∃ u i j, i+j = d ∧ Walk (D.H r) one (X (x r)) u i ∧ Walk (D.H r) one u v j ∧
      i+a ≤ D.φ r u ∧ D.φ r u < i+a+2*k := by
  have inc (u v) (e : (u,v) ∈ D.H r ∨ (v,u) ∈ D.H r) :
      D.φ r v ≤ D.φ r u+2*k := by
    by_contra! h
    apply small
    refine ⟨u,v,h,fun s ne => ?_⟩
    rcases e with b|b
    · exact (D.lip r s ne b).symm
    exact D.lip r s ne b
  induction p with
  | nil => rw [D.lo] at endAt; omega
  | @forward u v d _ e ih =>
    by_cases h : d+a ≤ D.φ r u
    · obtain ⟨z,i,j,eq,b,c,l,h'⟩ := ih h
      exact ⟨z,i,j+1,by unfold one; omega,b,c.forward e,l,h'⟩
    have := inc _ _ (.inl e)
    exact ⟨v,_,0,rfl,by exact Walk.forward (by assumption) e,.nil,endAt,by change D.φ r v < (d+1)+a+2*k; omega⟩
  | @backward v u d _ e ih =>
    by_cases h : d+a ≤ D.φ r u
    · obtain ⟨z,i,j,eq,b,c,l,h'⟩ := ih h
      exact ⟨z,i,j+1,by unfold one; omega,b,c.backward e,l,h'⟩
    have := inc _ _ (.inr e)
    exact ⟨v,_,0,rfl,by exact Walk.backward (by assumption) e,.nil,endAt,by change D.φ r v < (d+1)+a+2*k; omega⟩

theorem levels {r : R} (small : ¬Large D k r) (fit : 2*k*l < g) :
    ∃ f : Fin l ↪ V, ∀ i, ∃ d, Middle D r (f i) d := by
  have ex (i : Fin l) : ∃ v d, Middle D r v d ∧
      d+(2*k*i.val+1) ≤ D.φ r v ∧ D.φ r v < d+(2*k*i.val+1)+2*k := by
    have cap := Nat.mul_le_mul_left (2*k) i.isLt
    rw [Nat.mul_succ] at cap
    obtain ⟨u,d,e,b,c,z,l',r'⟩ := crossing D small (show 0 < 2*k*i.val+1 by omega)
      (D.walk r) (by rw [D.hi]; omega)
    exact ⟨u,d,⟨c,⟨e,b,z⟩,by omega,by omega⟩,l',r'⟩
  choose f d h using ex
  have diff (i j : Fin l) (lt : i < j) (eq : f i = f j) : False := by
    have cap := Nat.mul_le_mul_left (2*k) (show i.val+1 ≤ j.val from lt)
    rw [Nat.mul_succ] at cap
    have zi := h i
    rw [eq] at zi
    have := depth D zi.1 (h j).1
    have := (h j).2.1
    omega
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with u|u|u
    · exact (diff i j u eq).elim
    · exact u
    exact (diff j i u eq.symm).elim
  exact ⟨⟨f,inj⟩,fun i => ⟨d i,(h i).1⟩⟩
end VeryFaulty.Unit.Switch
