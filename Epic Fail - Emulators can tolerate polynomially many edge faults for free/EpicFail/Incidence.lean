import EpicFail.Charges
import Mathlib.Algebra.Field.ZMod

noncomputable section
namespace EpicFail.Incidence
open Cloud

abbrev Point (K : Type) := Bool × K × K
abbrev Vertex (K : Type) (d p : ℕ) := (Point K × Fin d) ⊕ Fin p
abbrev Tag (K : Type) (p : ℕ) := Point K ⊕ Fin p
abbrev Index (K : Type) (d : ℕ) := K × K × K × Fin d × Fin d

variable {K : Type} [Field K] {d p : ℕ}

def tag : Vertex K d p → Tag K p
  | .inl (a,_) => .inl a
  | .inr i => .inr i

def point : Vertex K d p → Point K
  | .inl (a,_) => a
  | .inr _ => (false,0,0)

def edge (z : Index K d) : Sym2 (Vertex K d p) :=
  let (x,y,m,i,j) := z
  s(.inl ((false,x,y),i),.inl ((true,m,x*m-y),j))

theorem inj : Function.Injective (edge (K := K) (d := d) (p := p)) := by
  rintro ⟨x,y,m,i,j⟩ ⟨a,b,c,k,l⟩ h
  simp [edge] at h
  grind

/-- Opposite-colored points (x,y) and (m,b) are incident when y+b=xm. -/
def Adj (a b : Point K) : Prop := a.1 ≠ b.1 ∧ a.2.1 * b.2.1 = a.2.2 + b.2.2

theorem Adj.flip {a b : Point K} (h : Adj a b) : Adj b a :=
  ⟨Ne.symm h.1, by rw [mul_comm,h.2,add_comm]⟩

theorem unique {u v x y : Point K} (ne : u ≠ x) (a : Adj u v)
    (b : Adj x v) (c : Adj u y) (e : Adj x y) : v = y := by
  have color : ∀ i j k : Bool, i ≠ k → j ≠ k → i = j := by decide
  have hux := color _ _ _ a.1 b.1
  have hvy := color _ _ _ a.flip.1 c.flip.1
  have hn : u.2.1 ≠ x.2.1 := by
    intro h
    have he : u.2.2 = x.2.2 := add_right_cancel (a.2.symm.trans (by rw [h,b.2]))
    exact ne (Prod.ext hux (Prod.ext h he))
  have prod : (u.2.1-x.2.1)*(v.2.1-y.2.1) = 0 := by
    rw [sub_mul,mul_sub,mul_sub,a.2,b.2,c.2,e.2]
    ring
  have h := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hn))
  have he : v.2.2 = y.2.2 := add_left_cancel (a.2.symm.trans (by rw [h,c.2]))
  exact Prod.ext hvy (Prod.ext h he)

variable [Fintype K] [DecidableEq K]

def graph (K : Type) [Field K] [Fintype K] [DecidableEq K] (d p : ℕ) : Edges (Vertex K d p) :=
  Finset.univ.image edge

theorem size : (graph K d p).card = Fintype.card K ^ 3 * d^2 := by
  rw [graph, Finset.card_image_of_injective _ inj]
  simp [Index]
  ring

omit [Field K] [DecidableEq K] in
theorem order : Fintype.card (Vertex K d p) = 2 * Fintype.card K ^ 2 * d + p := by
  simp [Vertex,Point,sq]

theorem mem {u v : Vertex K d p} (he : s(u,v) ∈ graph K d p) :
    tag u = .inl (point u) ∧ tag v = .inl (point v) ∧ Adj (point u) (point v) := by
  obtain ⟨⟨x,y,m,i,j⟩,_,eq⟩ := Finset.mem_image.mp he
  have a : Adj (false,x,y) (true,m,x*m-y) := ⟨by simp, by dsimp; ring⟩
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,rfl,a⟩
  · exact ⟨rfl,rfl,a.flip⟩

theorem simple (u : Vertex K d p) : s(u,u) ∉ graph K d p :=
  fun h => (mem h).2.2.1 rfl

theorem thin : Thin (graph K d p) tag := by
  intro u x v y hne uv xv uy xy
  obtain ⟨tu,tv,a⟩ := mem uv
  obtain ⟨tx,_,b⟩ := mem xv
  obtain ⟨_,ty,c⟩ := mem uy
  rw [tu,tx] at hne
  rw [tv,ty,unique (fun he => hne (congrArg Sum.inl he)) a b c (mem xy).2.2]

omit [Field K] in
theorem fiber_size (hd : 0 < d) (x : Vertex K d p) : (fiber tag x).card ≤ d := by
  let index : Vertex K d p → Fin d := Sum.elim Prod.snd (fun _ => ⟨0,hd⟩)
  refine le_trans ?_ (show (Finset.univ : Finset (Fin d)).card ≤ d by simp)
  refine Finset.card_le_card_of_injOn index (fun _ _ => Finset.mem_univ _) ?_
  intro a ha b hb eq
  have h : tag a = tag b := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
  cases a with
  | inl a =>
    obtain ⟨a,i⟩ := a
    cases b with
    | inl b =>
      obtain ⟨b,j⟩ := b
      exact congrArg Sum.inl (Prod.ext (Sum.inl.inj h) eq)
    | inr => simp [tag] at h
  | inr i =>
    cases b with
    | inl b => obtain ⟨b,j⟩ := b; simp [tag] at h
    | inr j => exact congrArg Sum.inr (Sum.inr.inj h)

end EpicFail.Incidence
