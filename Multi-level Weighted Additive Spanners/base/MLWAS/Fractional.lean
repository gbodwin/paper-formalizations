import MLWAS.Sampling
namespace MLWAS.Repair
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j a b k c N : ℕ} {D : Trip G}


def limit (D : Trip G) := D.len + 2*G.W

/-- The weight is a length, whereas the toll is charged to every traversal. -/
inductive Paid (G : Graph V) (fee : Sym2 V → ℝ) : V → V → ℕ → ℝ → Prop
  | zero (u) : Paid G fee u u 0 0
  | more {u v w l p} : s(u,v) ∈ G.E → Paid G fee v w l p →
      Paid G fee u w (G.w s(u,v)+l) (fee s(u,v)+p)

theorem paid_walk {fee : Sym2 V → ℝ} {q : ℝ} (h : Paid G fee x y d q) :
    Walk G G.E x y d := by
  induction h with
  | zero => exact .nil _
  | more e _ ih => exact .cons e ih

theorem avoid {u v : V} (h : Walk G H x y d) :
    Walk G (H.erase s(u,v)) x y d ∨ ∃ j ≤ d, Walk G H u y j := by
  induction h with
  | nil => exact Or.inl (.nil _)
  | @cons a b z k edge r ih =>
    by_cases q : s(a,b) = s(u,v)
    · rcases Sym2.eq_iff.mp q with ⟨e,_⟩ | ⟨_,e⟩
      · subst a; exact Or.inr ⟨_,le_rfl,.cons edge r⟩
      · subst b; exact Or.inr ⟨_,Nat.le_add_left ..,r⟩
    rcases ih with h|⟨l,m,n⟩
    · exact Or.inl (.cons (mem_erase.mpr ⟨q,edge⟩) h)
    exact Or.inr ⟨_,m.trans (Nat.le_add_left ..),n⟩

theorem pay_once (fee : Sym2 V → ℝ) (pos : ∀ e, 0 ≤ fee e) (sub : H ⊆ G.E)
    (h : Walk G H x y d) : ∃ j ≤ d, ∃ p ≤ ∑ e ∈ H, fee e, Paid G fee x y j p := by
  induction d using Nat.strong_induction_on generalizing H x y with
  | h d ih =>
    cases h with
    | nil => exact ⟨_,le_rfl,_,sum_nonneg (fun e _ => pos e),.zero _⟩
    | @cons a b z k e r =>
      have lt := (G.bounds _ (sub e)).1
      rcases avoid (u := x) (v := b) r with p | ⟨l,m,n⟩
      · obtain ⟨l,m,p',small,w⟩ := ih _ (by omega) ((erase_subset _ _).trans sub) p
        refine ⟨_,Nat.add_le_add_left m _,_,?_,.more (sub e) w⟩
        exact (add_le_add le_rfl small).trans (add_sum_erase _ fee e).le
      obtain ⟨l',m',p',small,w⟩ := ih _ (by omega) sub n
      exact ⟨l',by omega,_,small,w⟩

/-- Dual price condition. The finite draw type represents a rational
    probability distribution. No independence among different demands
    is required. -/
def Admissible (G : Graph V) (S : Finset V) (c N : ℕ) (draw : Fin N → Sym2 V) :=
  0 < c ∧ 0 < N ∧ (∀ i, draw i ∈ G.E) ∧
    ∀ D : Trip G, D.x ∈ S → D.y ∈ S → ∀ fee : Sym2 V → ℝ, (∀ e, 0 ≤ fee e) →
      ∃ j ≤ limit D, ∃ p : ℝ, (N:ℝ) * p ≤ c * ∑ i, fee (draw i) ∧ Paid G fee D.x D.y j p

def ExistsPlan (G : Graph V) (S : Finset V) (c : ℕ) :=
  ∃ N draw, Admissible G S c N draw

theorem integral (h : Spans G H (2*G.W) S) (hp : 0 < H.card) :
    ExistsPlan G S H.card := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥H = H.card by simp)).symm
  refine ⟨_,fun i => (e i).val,hp,hp,fun i => h.1 (e i).property,?_⟩
  intro D x y fee pos
  obtain ⟨d,r,hd⟩ := h.2 _ x _ y _ D.path
  obtain ⟨j,hj,p,small,q⟩ := pay_once fee pos h.1 r
  refine ⟨j,hj.trans hd,p,?_,q⟩
  have eq : ∑ i, fee (e i).val = ∑ a ∈ H, fee a := by
    rw [Equiv.sum_comp e (fun a : ↥H => fee a.val)]
    exact sum_attach H fee
  rw [eq]
  exact mul_le_mul_of_nonneg_left small (by positivity)

def active (G : Graph V) (S : Finset V) :=
  S.filter fun x => ∃ y ∈ S, y ≠ x ∧ ∃ d, Walk G G.E x y d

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
  · subst v; exact ⟨_,.nil _,Nat.zero_le _⟩
  have : u ∈ active G S := mem_filter.mpr ⟨hu,v,hv,n,d,w⟩
  simp [h] at this

end
end MLWAS.Repair
