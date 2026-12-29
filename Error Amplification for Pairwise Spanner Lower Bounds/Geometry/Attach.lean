import Final.Window
open Finset SimpleGraph Final
open scoped Classical
namespace Geometry
noncomputable section
variable {C R E : Type} {N : ℕ}

structure Label (C : Type) where
  val : C → ℤ
  side : C → Prop

def Valid (G : SimpleGraph C) (h : Label C) (M : ℤ) (e : Sym2 C) :=
  ∀ a b, G.Adj a b → h.val b ≤ h.val a + M ∧
   (h.val b = h.val a + M → h.side a → ¬h.side b → s(a,b) = e)

structure Bundle (C R E : Type) (N : ℕ) where
  foot : E → C
  head : E → R
  pos : 0 < N

namespace Bundle
variable (D : Bundle C R E N)

abbrev Node (C R E : Type) (N : ℕ) := C ⊕ R ⊕ (E × Fin N)

def root (r : R) : Node C R E N := .inr (.inl r)
def atD (e : E) (j : ℕ) : Node C R E N :=
  if j = 0 then .inl (D.foot e) else if h : j < N then .inr (.inr (e,⟨j,h⟩)) else root (D.head e)

def link (G : SimpleGraph C) (a b : Node C R E N) : Prop :=
  (∃ x y, G.Adj x y ∧ a = .inl x ∧ b = .inl y) ∨
  ∃ e i, i < N ∧ a = D.atD e i ∧ b = D.atD e (i+1)

def graph (G : SimpleGraph C) := fromRel (D.link G)

abbrev lift (G : SimpleGraph C) : G →g D.graph G where
  toFun := Sum.inl
  map_rel' := by
    intro a b hab
    exact (fromRel_adj ..).mpr ⟨fun h => hab.ne (Sum.inl.inj h),.inl (.inl ⟨a,b,hab,rfl,rfl⟩)⟩

lemma chain {V : Type} (G : SimpleGraph V) (x : ℕ → V) (n : ℕ)
    (adj : ∀ j < n, G.Adj (x j) (x (j+1))) : ∃ p : G.Walk (x 0) (x n), p.length = n := by
  induction n with
  | zero => exact ⟨.nil,rfl⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih fun j hj => adj j (by omega)
    exact ⟨p.concat (adj n (by omega)),by simp [hp]⟩

lemma up (G : SimpleGraph C) (e : E) :
    ∃ p : (D.graph G).Walk (.inl (D.foot e)) (root (D.head e)), p.length = N := by
  have a : D.atD e 0 = .inl (D.foot e) := by simp [atD]
  have b : D.atD e N = root (D.head e) := by simp [atD,D.pos.ne']
  rw [← a,← b]
  apply chain
  intro j hj
  apply (fromRel_adj ..).mpr
  refine ⟨?_,.inl (.inr ⟨e,j,hj,rfl,rfl⟩)⟩
  by_cases h : j+1 < N
  · by_cases hz : j = 0
    · subst j; simp [atD,h]
    simp [atD,h,hj,hz]
  by_cases hz : j = 0
  · subst j; simp [atD,h,root]
  simp [atD,h,hj,hz,root]

def ramp (x y m : ℤ) (N i : ℕ) : ℤ :=
  min (x+i*m) (y+(N-i : ℤ)*m)

lemma slope (x y m : ℤ) (hm : 0 ≤ m) (n i : ℕ) :
    ramp x y m n (i+1) ≤ ramp x y m n i + m ∧
    ramp x y m n i ≤ ramp x y m n (i+1) + m := by
  unfold ramp
  push_cast
  rw [← min_add_add_right, ← min_add_add_right]
  constructor <;> apply min_le_min <;> linarith

def extend (f : Label C) (g : Label R) (m : E → ℤ) : Label (Node C R E N) where
  val := Sum.elim f.val (Sum.elim g.val (fun p =>
    ramp (f.val (D.foot p.1)) (g.val (D.head p.1)) (m p.1) N p.2.val))
  side := Sum.elim f.side (Sum.elim g.side (fun p => g.side (D.head p.1)))

def Compatible (f : Label C) (g : Label R) (M : ℤ) (m : E → ℤ) :=
  ∀ e, 0 ≤ m e ∧ m e ≤ M ∧
    f.val (D.foot e) ≤ g.val (D.head e) + N*m e ∧
    g.val (D.head e) ≤ f.val (D.foot e) + N*m e ∧
    (m e = M → (f.side (D.foot e) ↔ g.side (D.head e)))

lemma along {f : Label C} {g : Label R} {m : E → ℤ} {M : ℤ}
    (h : D.Compatible f g M m) (e : E) (j : ℕ) (hj : j ≤ N) :
    (D.extend f g m).val (D.atD e j) =
      ramp (f.val (D.foot e)) (g.val (D.head e)) (m e) N j ∧
    (m e = M → ((D.extend f g m).side (D.atD e j) ↔ g.side (D.head e))) := by
  obtain ⟨_,_,x,y,z⟩ := h e
  by_cases hz : j = 0
  · subst j
    simpa [atD,extend,ramp,min_eq_left x] using z
  by_cases eq : j = N
  · subst j
    simp [atD,extend,ramp,root,min_eq_right y,hz]
  simp [atD,extend,hz,show j < N by omega]

lemma transfer {G : SimpleGraph C} {f : Label C} {g : Label R} {m : E → ℤ} {M : ℤ}
    {e : Sym2 C} (good : Valid G f M e) (h : D.Compatible f g M m) :
    Valid (D.graph G) (D.extend f g m) M (e.map Sum.inl) := by
  let l := D.extend f g m
  have aux (r : E) (i : ℕ) (hi : i < N) :
      l.val (D.atD r (i+1)) ≤ l.val (D.atD r i) + m r ∧
      l.val (D.atD r i) ≤ l.val (D.atD r (i+1)) + m r ∧
      (m r = M → (l.side (D.atD r i) ↔ l.side (D.atD r (i+1)))) := by
    obtain ⟨a,b⟩ := D.along h r i hi.le
    obtain ⟨c,d⟩ := D.along h r (i+1) hi
    dsimp only [l]
    rw [a,c]
    have t := slope (f.val (D.foot r)) (g.val (D.head r)) _ (h r).1 N i
    exact ⟨t.1,t.2,fun he => (b he).trans (d he).symm⟩
  have base (x y : C) (hxy : G.Adj x y) :
      l.val (.inl y) ≤ l.val (.inl x) + M ∧
      (l.val (.inl y) = l.val (.inl x) + M → l.side (.inl x) → ¬l.side (.inl y) →
        s(Sum.inl x,Sum.inl y) = e.map (@Sum.inl C (R ⊕ E × Fin N))) := by
    exact ⟨(good _ _ hxy).1,fun u v w => congrArg (Sym2.map Sum.inl) ((good _ _ hxy).2 u v w)⟩
  intro a b adj
  rcases (fromRel_adj ..).mp adj with ⟨_,(⟨x,y,hxy,rfl,rfl⟩|⟨r,i,hi,rfl,rfl⟩)|
      (⟨x,y,hxy,rfl,rfl⟩|⟨r,i,hi,rfl,rfl⟩)⟩
  · exact base _ _ hxy
  · obtain ⟨a,_,c⟩ := aux r i hi
    have u := (h r).2.1
    refine ⟨a.trans (add_le_add_right u _),fun t hs ht => ?_⟩
    change l.val _ = l.val _ + M at t
    exact (ht ((c (by omega)).mp hs)).elim
  · exact base _ _ hxy.symm
  · obtain ⟨_,b,c⟩ := aux r i hi
    have u := (h r).2.1
    refine ⟨b.trans (add_le_add_right u _),fun t hs ht => ?_⟩
    change l.val _ = l.val _ + M at t
    exact (ht ((c (by omega)).mpr hs)).elim

theorem reach {G : SimpleGraph C} (x y : E) {d : ℕ}
    (w : ∃ p : G.Walk (D.foot x) (D.foot y), p.length = d) :
    ∃ p : (D.graph G).Walk (root (D.head x)) (root (D.head y)), p.length = N+d+N := by
  obtain ⟨p,hp⟩ := w
  obtain ⟨a,ha⟩ := D.up G x
  obtain ⟨b,hb⟩ := D.up G y
  exact ⟨(a.reverse.append (p.map (D.lift G))).append b,by simp [ha,hb,hp]⟩
end Bundle
end
end Geometry
