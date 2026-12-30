import Coordinate62
set_option autoImplicit false
open Modular21 Periodic61 Hierarchy Hierarchy.Shortcut Fintype
open scoped Classical
noncomputable section
namespace Cyl
variable {l h m k t n : ℕ} (F : Alphabet l)


abbrev Nodes (k m : ℕ) := Vertex F k ⊕ Fin (m+1)
def road : Nodes F k m → Nodes F k m → Prop
  | .inl x,.inl y => Periodic61.edge F x y
  | .inr i,.inr j => j.val=i.val+1
  | _,_ => False
def rank : Nodes F k m → ℕ
  | .inl x => x.1.val
  | .inr i => i.val

theorem rises {x y : Nodes F k m} {n} (w : Walk (road F) x y n) :
    rank F y = rank F x+n := by
  induction w with
  | nil => simp
  | @step x y h =>
    cases x <;> cases y <;> first | exact h.1 | exact h | exact False.elim h
  | join _ _ i j => omega

theorem padded (u : k*l≤m) (ι : Nodes F k m ↪ Fin n) :
    Diameter (extend ι (road F)) m := by
  have b (x : Nodes F k m) : rank F x≤m := by
    cases x <;> simp [rank] <;> omega
  constructor
  · rintro x y ⟨z,w⟩
    have h := rises F (back_walk ι w)
    have r := b (Pad.back ι y)
    exact ⟨z,by omega,w⟩
  let f : ℕ → Nodes F k m := fun i => .inr ⟨min i m,by omega⟩
  have r := walk_line (R:=road F) f (n:=m) (fun i h => by
    change min (i+1) m = min i m+1
    omega)
  refine ⟨_,_,⟨_,extend_walk ι r⟩,?_⟩
  intro j w
  have s := rises F (back_walk ι w)
  simpa [rank,f] using s.le

def agrees (hk : 0<k) (x z : Nodes F k m) (a : Label F) :=
    ∀ v : Vertex F k, x=Sum.inl v → ∀ w : Vertex F k, z=Sum.inl w →
      (w.2 ⟨v.1.val%k,Nat.mod_lt _ hk⟩).val =
      ((v.2 ⟨v.1.val%k,Nat.mod_lt _ hk⟩).val+a.val.val)%F.modulus
theorem uniqueLabel (hk : 0<k) (hl : 2 ≤ l) (dflt : Label F)
    (x y : Nodes F k m) (e : road F x y) :
    ∃ a : Label F, agrees F hk x y a ∧ ∀ z, road F x z →
    (∀ v : Vertex F k, x=Sum.inl v → ∀ w : Vertex F k, z=Sum.inl w →
      (w.2 ⟨v.1.val%k,Nat.mod_lt _ hk⟩).val =
      ((v.2 ⟨v.1.val%k,Nat.mod_lt _ hk⟩).val+a.val.val)%F.modulus) → y=z := by
  cases x with
  | inr x =>
    cases y with
    | inl => exact False.elim e
    | inr y =>
      refine ⟨dflt,(by intro v h;cases h),?_⟩
      rintro (z|z) g _
      · exact False.elim g
      exact congrArg Sum.inr (Fin.ext (Eq.trans e (Eq.symm g)))
  | inl x =>
    cases y with
    | inr => exact False.elim e
    | inl y =>
      let i : Fin k := ⟨x.1.val%k,Nat.mod_lt _ hk⟩
      change Periodic61.edge F x y at e
      have g := e.2 i
      rw [ite_eq_left (show x.1.val%k=i.val from rfl)] at g
      obtain ⟨a,m,w⟩ := g
      have b := F.bound a m
      refine ⟨⟨⟨a,by have := Nat.le_mul_of_pos_left a (by omega : 0<l);omega⟩,m⟩,by rintro _ ⟨⟩ _ ⟨⟩;exact w,?_⟩
      rintro (z|z) h u
      · change Periodic61.edge F x z at h
        apply congrArg Sum.inl
        refine Prod.ext (Fin.ext (e.1.trans h.1.symm)) ?_
        funext j
        by_cases c : x.1.val%k=j.val
        · obtain rfl : j=i := Fin.ext c.symm
          exact Fin.ext (w.trans (u x rfl z rfl).symm)
        have k1 := e.2 j
        have k2 := h.2 j
        rw [ite_eq_right c] at k1 k2
        exact k1.trans k2.symm
      exact False.elim h
end Cyl
end
namespace Cyl
open Modular21 Periodic61 Hierarchy Hierarchy.Shortcut Fintype
variable {l h m k t n : ℕ} (F : Alphabet l)

theorem out (hk : 0<k) (hl : 2≤l) (a : Label F) :
    size (road F (k:=k) (m:=m)) ≤ card (Nodes F k m)*card (Label F) := by
  have p (e : Arcs (road F (k:=k) (m:=m))) := uniqueLabel F hk hl a _ _ e.property
  choose tag valid distinct using p
  rw [← Fintype.card_prod]
  apply Fintype.card_le_of_injective (fun e => (e.val.1,tag e))
  intro e f b
  obtain ⟨i,j⟩ := Prod.mk.inj b
  apply Subtype.ext
  apply Prod.ext i
  apply distinct e f.val.2
  · rw [i];exact f.property
  rw [i,j]
  exact valid f
end Cyl
