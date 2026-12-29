import OptimalInner.Attachment
import OptimalInner.Graph

/-! Common subdivision step on pages 13 and 18. Interior vertices retain
the identity of their parent arc. The contraction inequality applies even
to walks that reverse many times inside a subdivision. -/
namespace OptimalInner.Pipe
open Outer
variable {V : Type}

abbrev Point (V : Type) := V ⊕ (Arc × ℕ)

structure Bundle (V : Type) where
  active : Finset Arc
  tail : Arc → V
  head : Arc → V
  ψ : ℕ
  pos : 0 < ψ

namespace Bundle
variable (B : Bundle V)

def atIndex (e : Arc) (j : ℕ) : Point V :=
  if j = 0 then .inl (B.tail e) else if j = B.ψ then .inl (B.head e) else .inr (e,j)

def Link (x y : Point V) : Prop :=
  ∃ e ∈ B.active, ∃ j < B.ψ,
    (x = B.atIndex e j ∧ y = B.atIndex e (j+1)) ∨
    (y = B.atIndex e j ∧ x = B.atIndex e (j+1))

def Edge (R : V → V → Prop) (x y : Point V) :=
  B.Link x y ∨ ∃ u v, x = .inl u ∧ y = .inl v ∧ R u v

theorem first (e : Arc) : B.atIndex e 0 = .inl (B.tail e) := by simp [atIndex]
theorem last (e : Arc) : B.atIndex e B.ψ = .inl (B.head e) := by simp [atIndex,B.pos.ne']

theorem traverse (R : V → V → Prop) {e : Arc} (he : e ∈ B.active) :
    Travel (B.Edge R) (.inl (B.tail e)) (.inl (B.head e)) B.ψ :=
  ⟨B.atIndex e,B.first e,B.last e,fun i hi => Or.inl ⟨e,he,i,hi,Or.inl ⟨rfl,rfl⟩⟩⟩

theorem link_symm {x y : Point V} (h : B.Link x y) : B.Link y x := by
  obtain ⟨e,he,i,hi,eq⟩ := h
  exact ⟨e,he,i,hi,eq.symm⟩

variable (P : V → ℕ → Prop)

/-- Interpolate any predicate on endpoint budgets along each pipe. -/
def Within (x : Point V) (n : ℕ) : Prop :=
  match x with
  | .inl u => P u n
  | .inr (e,j) =>
    (∃ k, P (B.tail e) k ∧ k+j ≤ n) ∨ (∃ k, P (B.head e) k ∧ k+(B.ψ-j) ≤ n)

structure Closed : Prop where
  mono : ∀ x k l, k ≤ l → P x k → P x l
  forward : ∀ e ∈ B.active, ∀ k, P (B.tail e) k → P (B.head e) (k+B.ψ)
  reverse : ∀ e ∈ B.active, ∀ k, P (B.head e) k → P (B.tail e) (k+B.ψ)

theorem interpolate (cl : B.Closed P) {e : Arc} (he : e ∈ B.active)
    {i : ℕ} (hi : i ≤ B.ψ) (n : ℕ) :
    B.Within P (B.atIndex e i) n ↔
    (∃ k, P (B.tail e) k ∧ k+i ≤ n) ∨ (∃ k, P (B.head e) k ∧ k+(B.ψ-i) ≤ n) := by
  by_cases h₀ : i = 0
  · subst i
    rw [first]
    constructor
    · exact fun h => Or.inl ⟨n,h,le_rfl⟩
    · rintro (⟨k,h,le⟩ | ⟨k,h,le⟩)
      · exact cl.mono _ k n le h
      · exact cl.mono _ (k+B.ψ) n (by omega) (cl.reverse e he k h)
  by_cases h₁ : i = B.ψ
  · subst i
    rw [last]
    constructor
    · exact fun h => Or.inr ⟨n,h,by omega⟩
    · rintro (⟨k,h,le⟩ | ⟨k,h,le⟩)
      · exact cl.mono _ (k+B.ψ) n le (cl.forward e he k h)
      · exact cl.mono _ k n (by omega) h
  · simp only [atIndex,ite_eq_right h₀,ite_eq_right h₁,Within]

theorem step (cl : B.Closed P) {x y : Point V} {n : ℕ} (h : B.Link x y)
    (hx : B.Within P x n) : B.Within P y (n+1) := by
  obtain ⟨e,he,i,hi,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
  · rw [interpolate _ _ cl he hi.le] at hx
    rw [interpolate _ _ cl he (Nat.succ_le_of_lt hi)]
    rcases hx with ⟨k,h,le⟩ | ⟨k,h,le⟩
    · exact Or.inl ⟨k,h,by omega⟩
    · exact Or.inr ⟨k,h,by omega⟩
  · rw [interpolate _ _ cl he (Nat.succ_le_of_lt hi)] at hx
    rw [interpolate _ _ cl he hi.le]
    rcases hx with ⟨k,h,le⟩ | ⟨k,h,le⟩
    · exact Or.inl ⟨k,h,by omega⟩
    · exact Or.inr ⟨k,h,by omega⟩

theorem contract (cl : B.Closed P) {R : V → V → Prop}
    (inside : ∀ u v, R u v → ∀ n, P u n → P v (n+1)) {u v : V} {n : ℕ}
    (walk : Travel (B.Edge R) (.inl u) (.inl v) n) (start : P u 0) : P v n := by
  obtain ⟨π,es,et,w⟩ := walk
  have ih (i : ℕ) (le : i ≤ n) : B.Within P (π i) i := by
    induction i with
    | zero => rw [es]; exact start
    | succ i ih =>
      have h := ih (by omega)
      rcases w i le with e | ⟨x,y,hx,hy,e⟩
      · exact B.step P cl e h
      · rw [hx] at h
        rw [hy]
        exact inside _ _ e _ h
  have h := ih n le_rfl
  rw [et] at h
  exact h

end Bundle
end OptimalInner.Pipe

namespace OptimalInner.Pipe.Bundle
open Outer

variable {V : Type} [DecidableEq V] (B : Bundle V)

def nodes (s : Finset V) : Finset (Point V) :=
  (s.image Sum.inl) ∪ ((B.active ×ˢ Finset.Ico 1 B.ψ).image Sum.inr)

theorem count (s : Finset V) :
    (B.nodes s).card = s.card + B.active.card * (B.ψ-1) := by
  have dis : Disjoint (s.image (Sum.inl : V → Point V))
      ((B.active ×ˢ Finset.Ico 1 B.ψ).image Sum.inr) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,-,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,-,e⟩ := Finset.mem_image.mp hy
    contradiction
  rw [nodes,Finset.card_union_of_disjoint dis,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective,Finset.card_product,Nat.card_Ico]

theorem index_mem {s : Finset V} {e : Arc} (he : e ∈ B.active)
    (ht : B.tail e ∈ s) (hh : B.head e ∈ s) {i : ℕ} (hi : i ≤ B.ψ) :
    B.atIndex e i ∈ B.nodes s := by
  rw [atIndex,nodes]
  split
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,ht,rfl⟩)
  split
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hh,rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(e,i),Finset.mem_product.mpr ⟨he,Finset.mem_Ico.mpr (by omega)⟩,rfl⟩)

theorem endpoints {s : Finset V} {R : V → V → Prop}
    (base : ∀ e ∈ B.active, B.tail e ∈ s ∧ B.head e ∈ s)
    (inside : ∀ u v, R u v → u ∈ s ∧ v ∈ s)
    {x y : Point V} (edge : B.Edge R x y) : x ∈ B.nodes s ∧ y ∈ B.nodes s := by
  rcases edge with ⟨e,he,i,hi,eq⟩ | ⟨u,v,rfl,rfl,h⟩
  · obtain ⟨ht,hh⟩ := base e he
    have h₁ := B.index_mem he ht hh hi.le
    have h₂ := B.index_mem he ht hh (Nat.succ_le_of_lt hi)
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨h₁,h₂⟩
    · exact ⟨h₂,h₁⟩
  · obtain ⟨hu,hv⟩ := inside _ _ h
    exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,hu,rfl⟩),
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)⟩

omit [DecidableEq V] in
theorem loopless {R : V → V → Prop} (sep : ∀ e ∈ B.active, B.tail e ≠ B.head e)
    (inner : ∀ u, ¬R u u) (x : Point V) : ¬ B.Edge R x x := by
  rintro (⟨e,he,i,hi,eq⟩ | ⟨u,v,rfl,eq,edge⟩)
  · have ne : B.atIndex e i ≠ B.atIndex e (i+1) := by
      unfold atIndex
      rw [ite_eq_right (show i+1 ≠ 0 by omega)]
      split
      · split
        · exact fun eq => sep e he (Sum.inl.inj eq)
        · simp
      · rw [ite_eq_right hi.ne]
        split <;> simp
    rcases eq with ⟨h,h'⟩ | ⟨h,h'⟩ <;> exact ne (h.symm.trans h')
  · have := Sum.inl.inj eq
    subst v
    exact inner _ edge

end OptimalInner.Pipe.Bundle

/-! Track the support of all inner steps, independently of traversal count.
No simplification of an expanded walk is used for the budget argument. -/
namespace OptimalInner.Pipe
open Outer

variable {V K : Type} [DecidableEq K]
variable {B : Bundle V} {R : V → V → K → Prop}

inductive Log (B : Bundle V) (R : V → V → K → Prop) :
    Point V → Point V → ℕ → Finset K → Prop
  | nil (x) : Log B R x x 0 ∅
  | link {x y z n s} : B.Link x y → Log B R y z n s → Log B R x z (n+1) s
  | fee {x y z n s k} : R x y k → Log B R (.inl y) z n s →
      Log B R (.inl x) z (n+1) (insert k s)

namespace Log
variable {x y z : Point V} {s t : Finset K} {n r : ℕ}

theorem join (h : Log B R x y n s) (q : Log B R y z r t) :
    Log B R x z (n+r) (s ∪ t) := by
  induction h with
  | nil => simpa using q
  | link e _ ih => rw [Nat.succ_add]; exact .link e (ih q)
  | fee e _ ih => rw [Nat.succ_add,Finset.insert_union]; exact .fee e (ih q)

theorem reverse (sym : ∀ x y k, R x y k → R y x k) (h : Log B R x y n s) :
    Log B R y x n s := by
  induction h with
  | nil => exact .nil _
  | link e _ ih => simpa using ih.join (.link (B.link_symm e) (.nil _))
  | fee e _ ih =>
    simpa [Finset.union_comm] using ih.join (.fee (sym _ _ _ e) (.nil _))

theorem restrict (h : Log B R x y n s) (sub : s ⊆ t) :
    Travel (B.Edge (fun u v => ∃ k ∈ t, R u v k)) x y n := by
  induction h with
  | nil => exact Travel.stay _ _
  | link e _ ih => exact Travel.prepend (Or.inl e) (ih sub)
  | fee e _ ih =>
    obtain ⟨mem,le⟩ := Finset.insert_subset_iff.mp sub
    exact Travel.prepend (Or.inr ⟨_,_,rfl,rfl,_,mem,e⟩) (ih le)

theorem of_travel (h : Travel (B.Edge (fun u v => ∃ k, R u v k)) x y n) :
    ∃ s, Log B R x y n s := by
  induction n generalizing x with
  | zero =>
    obtain ⟨π,rfl,rfl,-⟩ := h
    exact ⟨_,.nil _⟩
  | succ n ih =>
    obtain ⟨u,e,w⟩ := Travel.cons_iff.mp h
    obtain ⟨s,log⟩ := ih w
    rcases e with h | ⟨a,b,rfl,rfl,k,h⟩
    · exact ⟨_,.link h log⟩
    · exact ⟨_,.fee h log⟩

theorem discount {P : V → ℕ → Prop} (cl : B.Closed P)
    (free : ∀ x y k, R x y k → ∀ b, P y b → P x b)
    (h : Log B R x y n s) (start : B.Within P y 0) :
    ∃ b, B.Within P x b ∧ b+s.card ≤ n := by
  induction h with
  | nil => exact ⟨0,start,by simp⟩
  | link e _ ih =>
    obtain ⟨b,p,le⟩ := ih start
    exact ⟨b+1,B.step P cl (B.link_symm e) p,by omega⟩
  | @fee u v z n a k e _ ih =>
    obtain ⟨b,p,le⟩ := ih start
    refine ⟨b,free _ _ _ e b p,?_⟩
    have : (insert k a).card ≤ a.card+1 := Finset.card_insert_le ..
    omega

end Log
end OptimalInner.Pipe
