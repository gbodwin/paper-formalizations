import MLWAS.LasVegas
namespace MLWAS.Continuous
open Finset
noncomputable section
open scoped Classical
variable {V : Type}
structure Graph (V : Type) where
  E : Edges V
  w : Sym2 V → ℝ
  W : ℝ
  pos : 0 ≤ W
  loopless : ∀ x, s(x,x) ∉ E
  bounds : ∀ e ∈ E, 0 < w e ∧ w e ≤ W

inductive Walk (G : Graph V) (H : Edges V) : V → V → ℝ → Prop
  | nil (x) : Walk G H x x 0
  | cons {x y z d} : s(x,y) ∈ H → Walk G H y z d → Walk G H x z (G.w s(x,y) + d)

variable {G : Graph V} {H K F : Edges V} {x y z : V} {d e : ℝ}

theorem Walk.mono (p : Walk G H x y d) (h : H ⊆ K) : Walk G K x y d := by
  induction p with
  | nil => exact .nil _
  | cons hxy _ ih => exact .cons (h hxy) ih

theorem Walk.append (p : Walk G H x y d) (q : Walk G H y z e) : Walk G H x z (d+e) := by
  induction p with
  | nil => simpa using q
  | cons h _ ih => rw [add_assoc]; exact .cons h (ih q)

theorem Walk.edge (h : s(x,y) ∈ H) : Walk G H x y (G.w s(x,y)) := by
  simpa using Walk.cons h (Walk.nil (G := G) y)

theorem Walk.rev (p : Walk G H x y d) : Walk G H y x d := by
  induction p with
  | nil => exact .nil _
  | @cons a b c k h _ ih =>
    rw [add_comm, Sym2.eq_swap (a := a) (b := b)]
    exact ih.append (.edge (by rwa [Sym2.eq_swap]))

/-- The finite walk comparison handles unreachable pairs vacuously. -/
def Covers (G : Graph V) (H : Edges V) (B : ℝ) (x y : V) : Prop :=
  ∀ d, Walk G G.E x y d → ∃ k, Walk G H x y k ∧ k ≤ d+B

def Spans (G : Graph V) (H : Edges V) (B : ℝ) (S : Finset V) : Prop :=
  H ⊆ G.E ∧ ∀ x ∈ S, ∀ y ∈ S, Covers G H B x y

inductive Paid (G : Graph V) (H : Edges V) (fee : Sym2 V → ℝ) : V → V → ℝ → ℝ → Prop
  | zero (u) : Paid G H fee u u 0 0
  | more {u v w l p} : s(u,v) ∈ H → Paid G H fee v w l p →
      Paid G H fee u w (G.w s(u,v)+l) (fee s(u,v)+p)

theorem paid_walk {fee : Sym2 V → ℝ} {q : ℝ} (h : Paid G H fee x y d q) :
    Walk G H x y d := by
  induction h with
  | zero => exact .nil _
  | more e _ ih => exact .cons e ih


theorem Paid.mono {fee : Sym2 V → ℝ} {q : ℝ} (p : Paid G H fee x y d q) (a : H ⊆ K) :
    Paid G K fee x y d q := by
  induction p with
  | zero => exact .zero _
  | more e _ ih => exact .more (a e) ih

theorem nonneg (sub : H ⊆ G.E) (p : Walk G H x y d) : 0 ≤ d := by
  induction p with
  | nil => exact le_rfl
  | cons h _ ih => exact add_nonneg (G.bounds _ (sub h)).1.le ih

def away (H : Edges V) (x : V) := H.filter fun e => x ∉ e

theorem trim (sub : H ⊆ G.E) (p : Walk G H x y d) (u : V) :
    (x ≠ u ∧ Walk G (away H u) x y d) ∨ y = u ∨
      ∃ z, s(u,z) ∈ H ∧ ∃ j, G.w s(u,z) + j ≤ d ∧ Walk G (away H u) z y j := by
  induction p with
  | @nil x =>
    by_cases eq : x = u
    · exact Or.inr (Or.inl eq)
    exact Or.inl ⟨eq,.nil _⟩
  | @cons x z y d e p ih =>
    rcases ih with ⟨n,q⟩|eq|⟨v,edge,j,le,w⟩
    · by_cases eq : x = u
      · subst x; exact Or.inr (Or.inr ⟨z,e,d,le_rfl,q⟩)
      exact Or.inl ⟨eq,.cons (mem_filter.mpr ⟨e,by simp [Ne.symm eq,Ne.symm n]⟩) q⟩
    · exact Or.inr (Or.inl eq)
    exact Or.inr (Or.inr ⟨v,edge,j,le.trans (le_add_of_nonneg_left (G.bounds _ (sub e)).1.le),w⟩)

theorem reduce (sub : H ⊆ G.E) (p : Walk G H x y d) (fee : Sym2 V → ℝ)
    (_pos : ∀ e, 0 ≤ fee e) :
    ∃ U ⊆ H, (∑ e ∈ U, G.w e) ≤ d ∧
      Paid G H fee x y (∑ e ∈ U, G.w e) (∑ e ∈ U, fee e) ∧ Walk G H x y (∑ e ∈ U, G.w e) := by
  induction H using Finset.strongInductionOn generalizing x d with
  | _ H ih =>
    rcases trim sub p x with ⟨ne,_⟩|eq|⟨z,e,j,l,q⟩
    · exact (ne rfl).elim
    · subst y; exact ⟨∅,empty_subset _,by simp [nonneg sub p],by simp; exact .zero _,by simp; exact .nil _⟩
    have a : away H x ⊆ H := filter_subset .. 
    have b : s(x,z) ∉ away H x := by simp [away]
    have lt : away H x ⊂ H := ⟨a,fun h => b (h e)⟩
    obtain ⟨U,u,s,r,w⟩ := ih _ lt (a.trans sub) q
    have n : s(x,z) ∉ U := fun h => b (u h)
    refine ⟨insert s(x,z) U,insert_subset e (u.trans a),?_⟩
    rw [sum_insert n,sum_insert n]
    exact ⟨(add_le_add le_rfl s).trans l,.more e (r.mono a),.cons e (w.mono a)⟩

def Short (G : Graph V) (H : Edges V) (x y : V) (d : ℝ) :=
  ∀ l, Walk G H x y l → d ≤ l

theorem shortest (sub : H ⊆ G.E) (h : ∃ d, Walk G H x y d) :
    ∃ d, Walk G H x y d ∧ Short G H x y d := by
  let U := (H.powerset.image fun A => ∑ e ∈ A, G.w e).filter (Walk G H x y)
  have ex : ∀ l, Walk G H x y l → ∃ t ∈ U, t ≤ l := by
    intro l w
    obtain ⟨A,s,b,_,r⟩ := reduce sub w (fun _ => 0) (fun _ => le_rfl)
    exact ⟨_,mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_powerset.mpr s,rfl⟩,r⟩,b⟩
  obtain ⟨d,w⟩ := h
  obtain ⟨t,u,_⟩ := ex _ w
  obtain ⟨v,hv,m⟩ := exists_min_image U id ⟨t,u⟩
  refine ⟨_,(mem_filter.mp hv).2,?_⟩
  intro l p
  obtain ⟨b,hb,s⟩ := ex _ p
  exact (m b hb).trans s

theorem pay_once (fee : Sym2 V → ℝ) (pos : ∀ e, 0 ≤ fee e) (sub : H ⊆ G.E)
    (h : Walk G H x y d) :
    ∃ j ≤ d, ∃ p ≤ ∑ e ∈ H, fee e, Paid G H fee x y j p ∧ Walk G H x y j ∧ Short G H x y j := by
  obtain ⟨t,q,r⟩ := shortest sub ⟨_,h⟩
  obtain ⟨A,s,l,p,w⟩ := reduce sub q fee pos
  exact ⟨_,l.trans (r _ h),_,sum_le_sum_of_subset_of_nonneg s (fun e _ _ => pos e),
    p,w,fun k z => l.trans (r _ z)⟩

structure Trip (G : Graph V) where
  x : V
  y : V
  len : ℝ
  path : Walk G G.E x y len
  shortest : Short G G.E x y len

def limit (D : Trip G) := D.len + 2*G.W

def demandsReach (G : Graph V) (P : Finset (V × V)) :=
  P.filter fun e => ∃ d, Walk G G.E e.1 e.2 d

def demandTrip (G : Graph V) (P : Finset (V × V)) (e : ↥(demandsReach G P)) : Trip G :=
  let h := shortest Subset.rfl (mem_filter.mp e.property).2
  ⟨e.val.1,e.val.2,h.choose,h.choose_spec.1,h.choose_spec.2⟩
def active (G : Graph V) (S : Finset V) :=
  S.filter fun x => ∃ y ∈ S, y ≠ x ∧ ∃ d, Walk G G.E x y d

variable {S : Finset V}
theorem active_lower (h : Spans G H (2*G.W) S) :
    (active G S).card ≤ 2*H.card := by
  apply incident
  intro u hu
  obtain ⟨hu,v,hv,ne,d,w⟩ := mem_filter.mp hu
  obtain ⟨j,q,_⟩ := h.2 _ hu _ hv _ w
  cases q with
  | nil => contradiction
  | cons e _ => exact ⟨_,e⟩

theorem trivial_level (h : active G S = ∅) : Spans G ∅ (2*G.W) S := by
  refine ⟨empty_subset _,?_⟩
  intro u hu v hv d w
  by_cases n : v = u
  · subst v; exact ⟨_,.nil _,by have := nonneg Subset.rfl w; have := G.pos; linarith⟩
  have : u ∈ active G S := mem_filter.mpr ⟨hu,v,hv,n,d,w⟩
  simp [h] at this

def network (G : Graph V) (S : ℕ → Finset V) (nested : Antitone S) :
    Problem (Sym2 V) where
  edges := G.E
  test i H := ∀ x ∈ S i, ∀ y ∈ S i, Covers G H (2*G.W) x y
  full _ _ _ _ _ _ p := ⟨_,p,le_add_of_nonneg_right (by have := G.pos; positivity)⟩
  relax h sub q x hx y hy d p := by
    obtain ⟨_,r,l⟩ := q x (nested h hx) y (nested h hy) _ p
    exact ⟨_,r.mono sub,l⟩

end
end MLWAS.Continuous

