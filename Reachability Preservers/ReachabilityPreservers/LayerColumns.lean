import ReachabilityPreservers.ShortBits

namespace ReachabilityPreservers.Network.Layer
open ReachabilityPreservers.Short
open Finset (range univ sum_congr sum_comm mul_sum sum_mul)
variable {V : Type*} [LinearOrder V] [Fintype V]

abbrev Column (G Q : Graph V) (d : ℕ) := ↥(vars G Q d)
abbrev Index (G Q : Graph V) (d : ℕ) := Column G Q d ⊕ Fin (labels G Q d).length

variable {G Q : Graph V} {d : ℕ}
def read (x : Column G Q d → ℚ) (i : Var V) :=
  if m : i ∈ vars G Q d then x ⟨i,m⟩ else 0

def unit (i : Var V) (j : Column G Q d) : ℤ := if i=j.val then 1 else 0
def useArc (p : Edge V) (i : ℕ) (e : Edge V) (j : Column G Q d) : ℤ :=
  if e.1=e.2 ∨ e ∈ G then unit (.arc p i e) j else 0

def arrive (p : Edge V) (i : ℕ) (u : V) (j : Column G Q d) : ℤ :=
  if i=0 then (if u=p.1 then unit (.val p) j else 0)
  else ∑ v, useArc p (i-1) (v,u) j

def depart (p : Edge V) (i : ℕ) (u : V) (j : Column G Q d) : ℤ :=
  if i=d then (if u=p.2 then unit (.val p) j else 0)
  else ∑ v, useArc p i (u,v) j

def conservation (k : Node V) (j : Column G Q d) : ℤ :=
  arrive k.1 k.2.1 k.2.2 j - depart k.1 k.2.1 k.2.2 j

def linear : Tag V → Column G Q d → ℤ
  | .half => fun j => 2 * ∑ p ∈ Q, unit (.val p) j
  | .unit p => fun j => -unit (.val p) j
  | .cost k => fun j => unit (.cap k.2) j - ∑ i ∈ range d, useArc k.1 i k.2 j
  | .supply k => conservation k
  | .demand k => fun j => -conservation k j

def shift (Q : Graph V) : Tag V → ℤ
  | .half => -(Q.card:ℤ)
  | .unit _ => 1
  | _ => 0

def matrix (G Q : Graph V) (d : ℕ) : LP (Column G Q d) (Index G Q d) where
  a := Sum.elim (fun i => unit i.val) (fun j => linear ((labels G Q d).get j))
  b := Sum.elim (fun _ => 0) (fun j => shift Q ((labels G Q d).get j))
  c := fun j => ∑ e ∈ G, unit (.cap e) j

variable (x : Column G Q d → ℚ)

theorem atom (i : Var V) : Short.val (unit i) x = read x i := by
  unfold read
  split
  next m =>
    let u : Column G Q d := ⟨i,m⟩
    have h (j : Column G Q d) : i=j.val ↔ u=j :=
      ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
    simp [Short.val,unit,h,ite_mul,u]
  next m =>
    have h (j : Column G Q d) : i ≠ j.val := fun e => m (e.symm ▸ j.property)
    simp [Short.val,unit,h]

theorem arc (p : Edge V) (i) (e) :
    Short.val (useArc p i e) x = flow G (read x) p i e := by
  unfold flow useArc
  split
  next h => simpa only [h,↓reduceIte] using atom x (.arc p i e)
  next _ => simp [Short.val]

theorem sums {A : Type*} (s : Finset A) (f : A → Column G Q d → ℤ) :
    Short.val (fun j => ∑ i ∈ s, f i j) x = ∑ i ∈ s, Short.val (f i) x := by
  simp only [Short.val,Int.cast_sum,sum_mul]
  rw [sum_comm]

theorem enter (p : Edge V) (i) (u) :
    Short.val (arrive p i u) x = incoming G (read x) p i u := by
  unfold arrive
  by_cases e : i=0
  · by_cases b : u=p.1
    · simpa only [incoming,e,b,↓reduceIte] using atom x (.val p)
    simp [incoming,e,b,Short.val]
  simp only [incoming,e,↓reduceIte]
  exact (sums x univ (fun v => useArc p (i-1) (v,u))).trans
    (sum_congr rfl fun _ _ => arc x _ _ _)

theorem leave (p : Edge V) (i) (u) :
    Short.val (depart p i u) x = outgoing G d (read x) p i u := by
  unfold depart
  by_cases e : i=d
  · by_cases b : u=p.2
    · simpa only [outgoing,e,b,↓reduceIte] using atom x (.val p)
    simp [outgoing,e,b,Short.val]
  simp only [outgoing,e,↓reduceIte]
  exact (sums x univ (fun v => useArc p i (u,v))).trans
    (sum_congr rfl fun _ _ => arc x _ _ _)

theorem diff (f g : Column G Q d → ℤ) : Short.val (fun j => f j - g j) x = Short.val f x - Short.val g x := by
  simp [Short.val,sub_mul,Finset.sum_sub_distrib]

theorem conserved (k : Node V) : Short.val (conservation k) x = balance G d k (read x) := by
  unfold conservation balance
  rw [diff,enter,leave]
end ReachabilityPreservers.Network.Layer
