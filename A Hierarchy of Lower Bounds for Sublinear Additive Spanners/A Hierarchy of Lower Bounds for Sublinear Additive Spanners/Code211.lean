import Darts211
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

namespace Steiner
open Fintype
variable {n m : ℕ} {W U : Type}

abbrev Ids (n m : ℕ) := Fin n ⊕ Dart m
def scale (m : ℕ) := 2*m+1
abbrev Code (n m : ℕ) :=
  (Dart m → Ids n m) × (Fin m → Fin (scale m*n+1))
variable (H : Net n m)
def back : Ids n m → H.W := Sum.elim H.port H.edge

def label (hn : 0<n) (v : H.W) : Ids n m :=
  if p : ∃ i, H.port i=v then .inl (Classical.choose p)
  else if q : ∃ i, H.edge i=v then .inr (Classical.choose q)
  else .inl ⟨0,hn⟩

theorem terminal (hn : 0<n) (x : Fin n) : label H hn (H.port x)=Sum.inl x := by
  have p : ∃ i, H.port i=H.port x := ⟨_,rfl⟩
  rw [label,dite_eq_left p,H.port.injective (Classical.choose_spec p)]

theorem incident (hn : 0<n) : back H ∘ (label H hn ∘ H.edge)=H.edge := by
  funext a
  simp only [Function.comp_apply,label]
  split
  · rename_i p;exact Classical.choose_spec p
  have q : ∃ i, H.edge i=H.edge a := ⟨_,rfl⟩
  rw [dite_eq_left q];exact Classical.choose_spec q

def code (hn : 0<n) : Code n m := (label H hn ∘ H.edge,fun i =>
  ⟨⌈(scale m:ℝ)*min (n:ℝ) (H.weight i)⌉₊,Nat.lt_succ_of_le (Nat.ceil_le.mpr (by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)))⟩)

def tick (C : Code n m) (a : Dart m) := (C.2 a.1).val
theorem tickBound (hn : 0<n) (a : Dart m) :
    (scale m:ℝ)*min (n:ℝ) (price H a) ≤ tick (code H hn) a ∧
    (tick (code H hn) a:ℝ) ≤ (scale m:ℝ)*price H a+1 := by
  have p : 0≤price H a := H.pos _
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one
    (by positivity : 0≤(scale m:ℝ)*min (n:ℝ) (price H a))).le.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) _)⟩

theorem sumBounds (hn : 0<n) (L : List (Dart m)) :
    (scale m:ℝ)*min (n:ℝ) (L.map (price H)).sum ≤ (L.map (tick (code H hn))).sum ∧
    ((L.map (tick (code H hn))).sum:ℝ) ≤ (scale m:ℝ)*(L.map (price H)).sum + L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨u,v⟩ := tickBound H hn a
    have p : 0≤price H a := H.pos _
    have q : 0≤(L.map (price H)).sum := List.sum_nonneg
      (fun x e => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp e;exact H.pos _)
    have w : min (n:ℝ) (price H a+(L.map (price H)).sum) ≤
        min (n:ℝ) (price H a)+min (n:ℝ) (L.map (price H)).sum := by
      simp only [min_def];split_ifs <;> linarith
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    constructor
    · exact (mul_le_mul_of_nonneg_left w (by positivity : 0≤(scale m:ℝ))).trans
        (by simpa only [mul_add] using add_le_add u ih.1)
    linarith [ih.2]

end Steiner
end Tower
end
