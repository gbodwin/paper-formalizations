import VFTEmulators.Reach
namespace VFTEmulators.Dual
open Finset
noncomputable section
abbrev Resource (V : Type*) := V ⊕ V × V
abbrev SetR (V : Type*) := Finset (Resource V)
variable {V : Type*} [DecidableEq V] {H : Graph V} {x y : V} {S T : Finset V}
    {k m n : ℕ} {X : SetR V} {p : V × V}

def internal (x y : V) (S : Finset V) : SetR V := (S \ {x,y}).image Sum.inl

def dir (x y : V) (b : Bool) : V × V := if b then (x,y) else (y,x)

inductive Demand (H : Graph V) (x y : V) (k : ℕ) : SetR V → Prop
  | plain {S : Finset V} {m : ℕ} : Trace (hop H) x y m S → m ≤ 2*k-1 →
      Demand H x y k (internal x y S)
  | pair {p : V × V} {S T : Finset V} {m n : ℕ} {b : Bool} :
      p.1 ≠ p.2 → Trace (hop H) p.1 (dir x y b).1 m S →
      Trace (hop H) p.2 (dir x y b).2 n T → m+n < k →
      Demand H x y k (insert (.inr p) (internal x y (S ∪ T)))

theorem internal_size (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    (internal x y S).card + 2 ≤ S.card := by
  have sub : ({x,y} : Finset V) ⊆ S := by intro v hv; simp at hv; rcases hv with rfl|rfl <;> assumption
  have eq := card_sdiff_add_card_eq_card sub
  rw [card_pair ne] at eq
  exact (Nat.add_le_add_right card_image_le 2).trans_eq eq

theorem rank (ne : x ≠ y) (h : Demand H x y k X) : X.card ≤ 2*k-1 := by
  cases h with
  | plain a le =>
    obtain ⟨hx,hy,c⟩ := hop_info a
    have := internal_size hx hy ne
    omega
  | @pair p S T m n b _ a d lt =>
    obtain ⟨_,i,c⟩ := hop_info a
    obtain ⟨_,j,g⟩ := hop_info d
    have both : x ∈ S ∪ T ∧ y ∈ S ∪ T := by
      cases b <;> simp [dir] at i j <;> simp [i,j]
    have := internal_size both.1 both.2 ne
    have := card_union_le S T
    apply (card_insert_le ..).trans
    omega

theorem nonempty (ne : x ≠ y) (fresh : s(x,y) ∉ H) (h : Demand H x y k X) :
    X.Nonempty := by
  cases h with
  | pair => exact insert_nonempty ..
  | plain a _ =>
    cases a with
    | nil => contradiction
    | @cons u v z m n S T e q =>
      obtain ⟨edge,_,rfl⟩ := e
      have h : v ≠ y := by rintro rfl; exact fresh edge.2
      exact ⟨.inl v,mem_image.mpr ⟨v,by simp [h,Ne.symm edge.1],rfl⟩⟩

variable [Fintype V]

open scoped Classical in
def family (H : Graph V) (x y : V) (k : ℕ) := univ.filter (Demand H x y k)

theorem in_family : X ∈ family H x y k ↔ Demand H x y k X := by simp [family]

def faults (X : SetR V) (x y : V) :=
  univ.filter fun v => v ≠ x ∧ v ≠ y ∧ Sum.inl v ∈ X

theorem avoids : Disjoint (internal x y S) X ↔ Disjoint S (faults X x y) := by
  constructor
  · intro h
    apply disjoint_left.mpr
    intro v hv mem
    obtain ⟨nx,ny,m⟩ := (mem_filter.mp mem).2
    exact disjoint_left.mp h (mem_image.mpr ⟨v,by simp [hv,nx,ny],rfl⟩) m
  intro h
  apply disjoint_left.mpr
  intro i hi m
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  simp at hv
  exact disjoint_left.mp h hv.1 (mem_filter.mpr ⟨mem_univ _,hv.2.1,hv.2.2,m⟩)

theorem clear_pair :
    Disjoint (insert (.inr p) (internal x y (S ∪ T))) X ↔
      .inr p ∉ X ∧ Disjoint S (faults X x y) ∧ Disjoint T (faults X x y) := by
  rw [disjoint_insert_left,avoids,disjoint_union_left]

end
end VFTEmulators.Dual
