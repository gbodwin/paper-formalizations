import VeryFaulty.Transfer

/-! Opposite trees share their nominated leaves with the core. All three
graphs live in a common vertex space after embedding the two trees. -/
namespace VeryFaulty.Unit.Identify
open Finset
variable {V I J A B : Type} {K : Edges V} {X : I → V} {Y : J → V}
  {P : Edges A} {Q : Edges B} {L g : ℕ}

def On (K : Edges V) (Z : V → Prop) :=
  ∀ ⦃x y⦄, (x,y) ∈ K → Z x ∧ Z y

structure Layout (X : I → V) (Y : J → V) (u : I → A) (v : J → B) where
  Z : V → Prop
  left : A ↪ V
  right : B ↪ V
  apart : ∀ a b, left a ≠ right b
  lx : ∀ i, left (u i) = X i
  ry : ∀ j, right (v j) = Y j
  xz : ∀ i, Z (X i)
  yz : ∀ j, Z (Y j)
  meetL : ∀ a, Z (left a) → ∃ i, u i = a
  meetR : ∀ b, Z (right b) → ∃ j, v j = b

variable {u : I → A} {v : J → B} (D : Layout X Y u v) [DecidableEq V]
def unionGraph (P : Edges A) (K : Edges V) (Q : Edges B) :=
  lift D.left P ∪ K ∪ lift D.right Q

theorem push {α : A → ℕ} {φ : V → ℕ} (f : A → V)
    (eq : ∀ a, φ (f a) = α a) (hp : Feasible P one α) :
    Feasible (lift f P) one φ := by
  intro x y h
  obtain ⟨⟨a,b⟩,he,hh⟩ := mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
  simpa only [mapEdge,eq,one] using hp he

theorem assemble (hon : On K D.Z) {μ : V → ℕ} {α : A → ℕ} {β : B → ℕ}
    (hp : Feasible P one α) (hk : Feasible K one μ) (hq : Feasible Q one β)
    (ha : ∀ i, α (u i) = μ (X i)) (hb : ∀ j, β (v j) = μ (Y j)) :
    ∃ φ, Feasible (unionGraph D P K Q) one φ ∧ (∀ z, D.Z z → φ z = μ z) ∧
      (∀ a, φ (D.left a) = α a) ∧ (∀ b, φ (D.right b) = β b) := by
  classical
  let φ := fun z => if D.Z z then μ z else
    Function.extend D.left α (Function.extend D.right β μ) z
  have hz (z) (h : D.Z z) : φ z = μ z := by simp [φ,h]
  have hl (a) : φ (D.left a) = α a := by
    by_cases h : D.Z (D.left a)
    · obtain ⟨i,rfl⟩ := D.meetL a h
      rw [hz _ h,D.lx,ha]
    · unfold φ
      rw [ite_eq_right h,D.left.injective.extend_apply]
  have hr (b) : φ (D.right b) = β b := by
    by_cases h : D.Z (D.right b)
    · obtain ⟨j,rfl⟩ := D.meetR b h
      rw [hz _ h,D.ry,hb]
    · unfold φ
      rw [ite_eq_right h,Function.extend_apply' _ _ _ (show ¬ ∃ a, D.left a = D.right b from
        fun ⟨a,e⟩ => D.apart a b e),D.right.injective.extend_apply]
  refine ⟨φ,?_,hz,hl,hr⟩
  intro x y h
  rcases mem_union.mp h with h|h
  · rcases mem_union.mp h with h|h
    · exact push _ hl hp h
    · rw [hz _ (hon h).1,hz _ (hon h).2]
      exact hk h
  · exact push _ hr hq h

/-- No root distances are needed here. Any two tree vertices can differ
by one unit in potential, even when a tree contains cycles. -/
theorem terminal (P : Edges A) (Q : Edges B) (hon : On K D.Z)
    (sep : Separated K X Y L) (i : I) (j : J) (hg : g ≤ 1)
    (far : Far K (X i) (Y j) (L+g)) :
    Far (unionGraph D P K Q) (X i) (Y j) (L+g) := by
  classical
  obtain ⟨μ,hμ,hx,hy,hl,hr,hmax⟩ := core_potential sep i j far
  let α := fun a => if D.Z (D.left a) then μ (D.left a) else 0
  let β := fun b => if D.Z (D.right b) then μ (D.right b) else L
  have ha (a) : α a ≤ g := by
    unfold α
    split
    · rename_i h
      obtain ⟨x,rfl⟩ := D.meetL _ h
      rw [D.lx]; exact hl x
    · omega
  have hb (b) : L ≤ β b ∧ β b ≤ L+g := by
    unfold β
    split
    · rename_i h
      obtain ⟨y,rfl⟩ := D.meetR _ h
      rw [D.ry]; exact ⟨hr y,hmax _⟩
    · omega
  have hp : Feasible P one α := by
    intro a b _
    have := ha a; have := ha b; unfold one; omega
  have hq : Feasible Q one β := by
    intro a b _
    have := hb a; have := hb b; unfold one; omega
  obtain ⟨φ,hφ,hz,_⟩ := assemble D hon hp hμ hq
    (by intro x; simp only [α,D.lx,D.xz,ite_true])
    (by intro y; simp only [β,D.ry,D.yz,ite_true])
  intro a p
  have h := potential hφ p
  rw [hz _ (D.xz i),hz _ (D.yz j),hx,hy,zero_add] at h
  exact h

theorem lemmaB4 (P : Edges A) (Q : Edges B) (hon : On K D.Z)
    (h : Forced K X Y L) :
    Separated (unionGraph D P K Q) X Y L ∧
    ∀ e ∈ K, ∃ i j, Walk (unionGraph D P K Q) one (X i) (Y j) L ∧
      ¬ Walk ((unionGraph D P K Q).erase e) one (X i) (Y j) L := by
  refine ⟨fun i j => terminal D P Q hon h.2.1 i j (g := 0) (by decide) (h.2.1 i j),?_⟩
  intro e he
  obtain ⟨i,j,p,hn⟩ := h.2.2 e he
  refine ⟨i,j,p.mono (fun _ m => mem_union_left _ (mem_union_right _ m)),?_⟩
  have sub := erase_subset e K
  have far : Far (K.erase e) (X i) (Y j) (L+1) := by
    intro a q
    have := h.2.1 i j a (q.mono sub)
    by_contra! small
    exact hn (by rwa [show L = a by omega])
  have lb := terminal D P Q (fun _ _ m => hon (sub m))
    (fun x y a q => h.2.1 x y a (q.mono sub)) i j le_rfl far
  intro q
  apply Nat.not_succ_le_self L
  apply lb L
  apply q.mono
  intro f hf
  simp only [unionGraph,mem_union,mem_erase] at hf ⊢
  tauto

end VeryFaulty.Unit.Identify
