import Hierarchy.Core
set_option autoImplicit false
namespace Hierarchy.High
open scoped Classical
open Fintype Finset Upper
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {t γ : ℕ}

abbrev Row (V : Type) (γ : ℕ) := Fin (γ+1) → V
def atV (p : Row V γ) (i : ℕ) := p ⟨min i γ,by omega⟩
def firstEdge (p : Row V γ) := (atV p 0,atV p 1)
def lastV (p : Row V γ) := atV p γ

def Good (G : Graph V) (p : Row V γ) :=
  Function.Injective p ∧ ∀ i, i < γ → G.adj (atV p i) (atV p (i+1))

theorem batch (h : Girth G γ) (hg : 0 < γ) (hn : 0 < Fintype.card V)
    (deg : ∀ x, 4*t+2*γ+1 ≤ (nbr G univ x).card)
    (F : Edges V) (hf : F.card ≤ Fintype.card V*t) :
    ∃ B : Finset (Row V γ), t^γ ≤ B.card ∧ B.card ≤ Fintype.card V ∧
      (B.image lastV).card ≤ 1 ∧ Set.InjOn (firstEdge (V := V) (γ := γ)) ↑B ∧
      ∀ p ∈ B, Good G p ∧ firstEdge p ∉ F := by
  let H := remove G F
  obtain ⟨U,⟨x,m⟩,d⟩ := room G hn deg F hf
  have hh : Girth H γ := subGirth h (fun _ _ a => a.1)
  let Z := front H U x γ
  have large : t^γ ≤ Z.card := by
    have a := volume hh d x (show γ-1 < γ by omega)
    rw [Nat.sub_add_cancel hg] at a
    exact (show t^γ = t*t^(γ-1) by rw [← pow_succ',Nat.sub_add_cancel hg]).le.trans
      ((Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans (d x m))).trans a)
  have get (z : Z) : ∃ p : H.simple.Walk z.val x, p.IsPath ∧ p.length=γ :=
    (mem_filter.mp z.property).2
  choose p path len using get
  let row (z : Z) : Row V γ := fun i => (p z).getVert i
  have eq (z : Z) (i : ℕ) (hi : i ≤ γ) : atV (row z) i = (p z).getVert i := by
    simp [atV,row,min_eq_left hi]
  have start (z : Z) : atV (row z) 0 = z.val := by rw [eq _ _ (by omega)];simp
  have inj : Function.Injective row := by
    intro a b e
    apply Subtype.ext
    rw [← start,← start,e]
  refine ⟨univ.image row,?_,?_,?_,?_,?_⟩
  · simpa [card_image_of_injective _ inj] using large
  · rw [card_image_of_injective _ inj,card_univ,card_coe]
    exact card_le_univ _
  · apply le_trans (b := ({x} : Finset V).card) _ (by simp)
    apply card_le_card
    intro z hz
    obtain ⟨_,h',rfl⟩ := mem_image.mp hz
    obtain ⟨y,_,rfl⟩ := mem_image.mp h'
    rw [mem_singleton,lastV,eq _ _ le_rfl,← len y]
    simp
  · intro u hu v hv e
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    obtain ⟨b,_,rfl⟩ := mem_image.mp hv
    have ee : atV (row a) 0 = atV (row b) 0 := congrArg Prod.fst e
    rw [start,start] at ee
    exact congrArg row (Subtype.ext ee)
  · intro u hu
    obtain ⟨z,_,rfl⟩ := mem_image.mp hu
    have e (i : ℕ) (hi : i < γ) : H.adj (atV (row z) i) (atV (row z) (i+1)) := by
      rw [eq _ _ hi.le,eq _ _ hi]
      exact (p z).adj_getVert_succ (by rw [len];exact hi)
    refine ⟨⟨?_,fun i hi => (e i hi).1⟩,fun m => (e 0 hg).2 (.inl m)⟩
    intro a b g
    apply Fin.ext
    exact (path z).getVert_injOn (show a.val ≤ (p z).length by rw [len];omega)
      (show b.val ≤ (p z).length by rw [len];omega) g

theorem reserve (h : Girth G γ) (hg : 0 < γ) (hn : 0 < Fintype.card V)
    (deg : ∀ x, 4*t+2*γ+1 ≤ (nbr G univ x).card) (i : ℕ) (hi : i ≤ t) :
    ∃ B : Finset (Row V γ), i*t^γ ≤ B.card ∧ B.card ≤ Fintype.card V*i ∧
      (B.image lastV).card ≤ i ∧ Set.InjOn (firstEdge (V := V) (γ := γ)) ↑B ∧ ∀ p ∈ B, Good G p := by
  induction i with
  | zero => exact ⟨∅,by simp⟩
  | succ i ih =>
    obtain ⟨A,la,ua,ca,ia,ga⟩ := ih (by omega)
    obtain ⟨B,lb,ub,cb,ib,gb⟩ := batch h hg hn deg (A.image firstEdge)
      (card_image_le.trans (ua.trans (Nat.mul_le_mul_left _ (show i ≤ t by omega))))
    have ne {a b} (m : a ∈ A) (n : b ∈ B) : firstEdge a ≠ firstEdge b :=
      fun e => (gb b n).2 (mem_image.mpr ⟨a,m,e⟩)
    have dis : Disjoint A B := disjoint_left.mpr (fun _ a b => ne a b rfl)
    refine ⟨A ∪ B,?_,?_,?_,?_,?_⟩
    · rw [card_union_of_disjoint dis,Nat.succ_mul];omega
    · rw [card_union_of_disjoint dis,Nat.mul_succ];omega
    · rw [image_union]
      exact (card_union_le _ _).trans (by omega)
    · intro u hu v hv e
      rcases mem_union.mp hu with m|m <;> rcases mem_union.mp hv with n|n
      · exact ia m n e
      · exact (ne m n e).elim
      · exact (ne n m e.symm).elim
      · exact ib m n e
    · intro p hp
      exact (mem_union.mp hp).elim (ga p) (fun g => (gb p g).1)
end
end Hierarchy.High
