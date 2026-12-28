import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

namespace BH
open Finset
variable {V J : Type}

abbrev Graph (V : Type) := V → V → ℤ → Prop

inductive Walk (G : Graph V) : V → V → ℤ → ℕ → Prop where
| nil (u) : Walk G u u 0 0
| cons {u v t w c m} : G u v w → Walk G v t c m → Walk G u t (w+c) (m+1)

def Shortest (G : Graph V) (u v : V) (w : ℤ) : Prop :=
  (∃ m, Walk G u v w m) ∧ ∀ c m, Walk G u v c m → w ≤ c

def Aug (G : Graph V) (H : Finset (V × V)) : Graph V := fun u v w =>
  G u v w ∨ ∃ e ∈ H, ((e.1 = u ∧ e.2 = v) ∨ (e.2 = u ∧ e.1 = v)) ∧ Shortest G u v w

/-- H stores one ordered representative per undirected shortcut. -/
def Exact (G : Graph V) (H : Finset (V × V)) (D : ℕ) : Prop :=
  (∀ e ∈ H, ∃ w, Shortest G e.1 e.2 w) ∧
  ∀ u v w, Shortest G u v w → ∃ m ≤ D, Walk (Aug G H) u v w m

structure Calibration (G : Graph V) (h : V → ℕ) (A : V → Prop) (f : V → ℤ) : Prop where
  bound : ∀ {u v w}, G u v w → f v ≤ f u + w
  tight : ∀ {u v w}, G u v w → f v = f u + w → A u → h v = h u + 1 ∧ A v

variable {G : Graph V} {h : V → ℕ} {A : V → Prop} {f : V → ℤ} {u v : V} {w : ℤ} {m : ℕ}

theorem expand (b : Calibration G h A f) (p : Walk G u v w m) :
    f v ≤ f u + w ∧ (f v = f u + w → A u → h v = h u + m ∧ A v) := by
  induction p with
  | nil => simp
  | cons he _ ih =>
    have h1 := b.bound he
    constructor
    · omega
    intro eq ha
    obtain ⟨_, ha'⟩ := b.tight he (by omega) ha
    obtain ⟨_, ht⟩ := ih.2 (by omega) ha'
    exact ⟨by omega, ht⟩

noncomputable def charge (h : V → ℕ) (A : V → Prop) (i : ℕ) (e : V × V) : ℕ := by
  classical
  exact if A e.1 ∧ A e.2 ∧ i ≤ h e.1 ∧ i ≤ h e.2 then
    max (h e.1) (h e.2) - min (h e.1) (h e.2) else 0

theorem charge_mono {i j : ℕ} (hij : i ≤ j) (e : V × V) :
    charge h A j e ≤ charge h A i e := by
  unfold charge
  split_ifs <;> simp_all; grind

theorem charge_jump (H : Finset (V × V)) {e} (he : e ∈ H)
    (hu : A u) (hv : A v) (hl : h u ≤ h v)
    (hor : (e.1 = u ∧ e.2 = v) ∨ (e.2 = u ∧ e.1 = v)) :
    h v + ∑ x ∈ H, charge h A (h v) x ≤ h u + ∑ x ∈ H, charge h A (h u) x := by
  classical
  rw [← add_sum_erase _ _ he, ← add_sum_erase H (charge h A (h u)) he]
  have hm := sum_le_sum (s := H.erase e) (fun x _ => charge_mono (h:=h) (A:=A) hl x)
  have hh : h v + charge h A (h v) e ≤ h u + charge h A (h u) e := by
    rcases hor with ⟨a,b⟩|⟨a,b⟩ <;> unfold charge <;> rw [a,b] <;> split_ifs <;> grind
  omega

theorem compress (b : Calibration G h A f) {H : Finset (V × V)} (p : Walk (Aug G H) u v w m) :
    f v ≤ f u + w ∧ (f v = f u + w → A u →
      h v ≤ h u + m + ∑ x ∈ H, charge h A (h u) x) := by
  induction p with
  | nil => simp
  | @cons u v t w c m e _ ih =>
    rcases e with he|⟨x,hx,hor,⟨⟨r,pr⟩,_⟩⟩
    · have h1 := b.bound he
      refine ⟨by omega, fun eq a => ?_⟩
      obtain ⟨hl,av⟩ := b.tight he (by omega) a
      have := ih.2 (by omega) av
      have hm := sum_le_sum (s := H) (fun y _ => charge_mono (h:=h) (A:=A)
        (show h u ≤ h v by omega) y)
      omega
    · have h1 := expand b pr
      refine ⟨by omega, fun eq a => ?_⟩
      obtain ⟨hl,av⟩ := h1.2 (by omega) a
      have := ih.2 (by omega) av
      have hm := charge_jump (h:=h) H hx a av (by omega) hor
      omega

theorem packing [Fintype J] {H : Finset (V × V)} {D L C : ℕ}
    (solution : Exact G H D) (A : J → V → Prop)
    (path : ∀ j, ∃ f u v w, Calibration G h (A j) f ∧ A j u ∧ h u = 0 ∧ h v = L ∧
      Walk G u v w L ∧ f v = f u + w)
    (load : ∀ e, ∑ j, charge h (A j) 0 e ≤ C) :
    Fintype.card J * L ≤ Fintype.card J * D + H.card * C := by
  have each (j : J) : L ≤ D + ∑ e ∈ H, charge h (A j) 0 e := by
    obtain ⟨f,u,v,w,b,a,hu,hv,p,eq⟩ := path j
    have ps : Shortest G u v w := ⟨⟨L,p⟩, fun c m q => by have := (expand b q).1; omega⟩
    obtain ⟨m,hm,q⟩ := solution.2 u v w ps
    have := (compress b q).2 eq a
    rw [hu] at this
    omega
  have ht := sum_le_sum (s := (univ : Finset J)) (fun j _ => each j)
  rw [sum_add_distrib, sum_comm (s := univ) (t := H)] at ht
  have hh := sum_le_sum (s := H) (fun e _ => load e)
  simp [sum_const] at ht hh
  omega
end BH
#print axioms BH.packing
