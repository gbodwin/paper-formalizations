import FigureOne

namespace MLWAS.Continuous.Caption
open Finset FigureOne
noncomputable section

def draw (A : Finset FigureOne.E) : Edges ℕ :=
  A.image fun p => s(p.1,p.2)

def spokes : Edges ℕ :=
  ({6,7,8,11,13,16,17,18} : Finset ℕ).image fun x => s(x,12)

def near (v : ℕ) := v = 12 ∨ s(v,12) ∈ spokes
instance (v : ℕ) : Decidable (near v) := by unfold near; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem drawing : (draw top).card = 9 ∧ spokes.card = 8 ∧
    spokes ⊆ draw top ∪ draw inner ∧
    (∀ p ∈ top, near p.1 ∧ near p.2) ∧
    s(6,12) ∈ draw top ∧ s(18,12) ∈ draw top := by decide +kernel

variable {x y z u : ℕ} {G : Graph ℕ} {B d a : ℝ} {S : Finset ℕ} {H : Edges ℕ}

theorem oriented {A : Finset FigureOne.E} (h : s(x,y) ∈ draw A) :
    (x,y) ∈ A ∨ (y,x) ∈ A := by
  obtain ⟨⟨i,j⟩,m,e⟩ := mem_image.mp h
  change s(i,j) = s(x,y) at e
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl m
  · exact .inr m

theorem supported (w : Walk G (draw top) x y d) (ne : x ≠ y) : near x := by
  cases w with
  | nil => exact (ne rfl).elim
  | cons e _ =>
    rcases oriented e with a | a
    · exact (drawing.2.2.2.1 _ a).1
    · exact (drawing.2.2.2.1 _ a).2

theorem arm (h : spokes ⊆ G.E) (f : near x) :
    ∃ j, Walk G spokes x 12 j ∧ j ≤ G.W := by
  rcases f with rfl | m
  · exact ⟨_,.nil _,G.pos⟩
  · exact ⟨_,.edge m,(G.bounds _ (h m)).2⟩

def Minimum (G : Graph ℕ) (S : Finset ℕ) (B : ℝ) :=
  Spans G (draw top) B S ∧ ∀ K, Spans G K B S → (draw top).card ≤ K.card

theorem star (t : Spans G (draw top) B S) (i : draw inner ⊆ G.E)
    (low : ∀ e ∈ G.E, a ≤ G.w e) (b : 2*G.W ≤ B+a) :
    Spans G spokes B S ∧ spokes.card < (draw top).card := by
  have h := drawing.2.2.1.trans (union_subset t.1 i)
  refine ⟨⟨h,?_⟩,by rw [drawing.1,drawing.2.1]; decide⟩
  intro x hx y hy d p
  obtain ⟨_,w,q⟩ := t.2 x hx y hy d p
  by_cases ne : x = y
  · subst y
    exact ⟨_,.nil _,(nonneg t.1 w).trans q⟩
  have l : a ≤ d := by
    cases p with
    | nil => exact (ne rfl).elim
    | cons e r => exact (low _ e).trans (le_add_of_nonneg_right (nonneg Subset.rfl r))
  obtain ⟨_,u,f⟩ := arm h (supported w ne)
  obtain ⟨_,v,g⟩ := arm h (supported w.rev (Ne.symm ne))
  exact ⟨_,u.append v.rev,by linarith⟩

theorem small_budget (t : Minimum G S B) (i : draw inner ⊆ G.E)
    (low : ∀ e ∈ G.E, a ≤ G.w e) : B+a < 2*G.W := by
  by_contra! b
  obtain ⟨f,m⟩ := star t.1 i low b
  exact m.not_ge (t.2 _ f)

theorem no_twoW (t : Minimum G S B) (i : draw inner ⊆ G.E) : B < 2*G.W := by
  simpa using small_budget t i (a:=0) (fun e h => (G.bounds e h).1.le)

def pinch (u x : ℕ) := if x = u then 12 else x

theorem project (sub : H ⊆ G.E) (leaf : ∀ v, s(u,v) ∈ H → v = 12)
    (w : Walk G H x y d) :
    ∃ j, Walk G (H.erase s(u,12)) (pinch u x) (pinch u y) j ∧ j ≤ d := by
  induction w with
  | nil => exact ⟨_,.nil _,le_rfl⟩
  | @cons x z y k e _ ih =>
    obtain ⟨j,p,b⟩ := ih
    have a := b.trans (le_add_of_nonneg_left (G.bounds _ (sub e)).1.le)
    by_cases hx : x = u
    · subst x
      have r := leaf _ e
      have eq : pinch u u = pinch u z := by simp [pinch,r]
      rw [eq]
      exact ⟨j,p,a⟩
    by_cases hz : z = u
    · subst z
      have r := leaf x (by rwa [Sym2.eq_swap])
      have eq : pinch u x = pinch u u := by simp [pinch,r]
      rw [eq]
      exact ⟨j,p,a⟩
    have m : s(x,z) ≠ s(u,12) := by simp [hx,hz]
    rw [show pinch u z = z from ite_eq_right hz] at p
    rw [show pinch u x = x from ite_eq_right hx]
    exact ⟨_,.cons (mem_erase.mpr ⟨m,e⟩) p,add_le_add_right b _⟩

theorem terminal (t : Minimum G S B) (e : s(u,12) ∈ draw top)
    (leaf : ∀ v, s(u,v) ∈ draw top → v = 12) : u ∈ S := by
  by_contra m
  have h := card_erase_lt_of_mem e
  refine h.not_ge (t.2 _ ⟨(erase_subset _ _).trans t.1.1,?_⟩)
  intro x hx y hy d p
  obtain ⟨_,w,b⟩ := t.1.2 x hx y hy _ p
  obtain ⟨j,r,l⟩ := project t.1.1 leaf w
  have xne : x ≠ u := fun eq => m (eq ▸ hx)
  have yne : y ≠ u := fun eq => m (eq ▸ hy)
  rw [show pinch u x = x from ite_eq_right xne,show pinch u y = y from ite_eq_right yne] at r
  exact ⟨_,r,l.trans b⟩

def height (v : ℕ) := v/5 + v%5

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem geom :
    (∀ p ∈ inner, height p.2 ≤ height p.1 + 1 ∧ height p.1 ≤ height p.2 + 1) ∧
    (∀ p ∈ top, (p.1 = 6 ∨ p.1 = 18 → p.2 = 12) ∧
      (p.2 = 6 ∨ p.2 = 18 → p.1 = 12)) := by decide +kernel

theorem rise (i : draw inner ⊆ G.E) (pos : 0 ≤ a) (low : ∀ e ∈ G.E, a ≤ G.w e)
    (w : Walk G (draw inner) x y d) : (height y:ℝ)*a ≤ height x*a+d := by
  induction w with
  | nil => simp
  | @cons x z y k e _ ih =>
    have b : height z ≤ height x + 1 := by
      rcases oriented e with q|q
      · exact (geom.1 _ q).1
      · exact (geom.1 _ q).2
    have j : (height z:ℝ) ≤ height x + 1 := by exact_mod_cast b
    linarith [mul_le_mul_of_nonneg_right j pos, low _ (i e)]

theorem necessary (t : Minimum G S B) (i : Spans G (draw inner) B S)
    (pos : 0 ≤ a) (low : ∀ e ∈ G.E, a ≤ G.w e) :
    4*a-2*G.W ≤ B ∧ B < 2*G.W-a ∧ 5*a < 4*G.W := by
  have f : ∀ v, v = 6 ∨ v = 18 → ∀ z, s(v,z) ∈ draw top → z = 12 := by
    intro v hv z m
    rcases oriented m with q|q
    · exact (geom.2 _ q).1 hv
    · exact (geom.2 _ q).2 hv
  obtain ⟨e,h⟩ := drawing.2.2.2.2
  have m := terminal t e (f _ (.inl rfl))
  have n := terminal t h (f _ (.inr rfl))
  have p := t.1.1 e
  have q := t.1.1 h
  obtain ⟨d,w,r⟩ := i.2 6 m 18 n _ ((Walk.edge p).append (Walk.edge q).rev)
  have s := rise i.1 pos low w
  rw [show height 18 = 6 by decide,show height 6 = 2 by decide] at s
  norm_num at s
  have b := small_budget t i.1 low
  have u := (G.bounds _ p).2
  have v := (G.bounds _ q).2
  refine ⟨by linarith,by linarith,by linarith⟩

theorem unit_impossible (unit : G.W = 1) (low : ∀ e ∈ G.E, G.w e = 1)
    (t : Minimum G S B) (i : Spans G (draw inner) B S) : False := by
  have b := (necessary t i (a:=1) (by norm_num) (fun e h => (low e h).ge)).2.2
  linarith
end
end MLWAS.Continuous.Caption
