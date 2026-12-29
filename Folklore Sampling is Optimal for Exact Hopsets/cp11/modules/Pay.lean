import Scopes
import Charging
namespace BH.Source
open Finset BH.Sample
open Classical
variable {V : Type} {G F : Network V} {E : Finset (V × V)} {u v t : V} {c a : ℝ} {m k : ℕ}

def Extensions (G F : Network V) (E : Finset (V × V)) :=
  ∀ u v c, F u v c → G u v c ∨
    (∃ e ∈ E, ((e.1 = u ∧ e.2 = v) ∨ (e.2 = u ∧ e.1 = v)) ∧ ∃ k, Trip G u v c k)

theorem trip_join (p : Trip G u v c m) (q : Trip G v t a k) : Trip G u t (c+a) (m+k) := by
  induction p with
  | nil => simpa using q
  | cons e _ ih => rw [add_assoc,Nat.succ_add];exact .cons e (ih q)

theorem pay (ext : Extensions G F E) (p : Trip F u t c m) :
    ∃ k, Trip G u t c k ∧ ∀ (h : V → ℕ) (A : V → Prop),
    (∀ x i j a b, Trip G u x a i → Trip G x t b j → a+b=c → A x ∧ h x = h u+i) →
    h t ≤ h u + m + ∑ e ∈ E, charge h A (h u) e := by
  induction p with
  | nil => exact ⟨0,.nil _,fun h A _ => by omega⟩
  | @cons u v t a b m edge _ ih =>
    obtain ⟨j,p,w⟩ := ih
    have dec : ∃ i, Trip G u v a i ∧ (i=1 ∨
        ∃ e ∈ E, ((e.1 = u ∧ e.2 = v) ∨ (e.2 = u ∧ e.1 = v))) := by
      rcases ext _ _ _ edge with g|⟨e,he,dir,i,q⟩
      · exact ⟨1,by simpa using Trip.cons g (Trip.nil v),Or.inl rfl⟩
      exact ⟨i,q,Or.inr ⟨e,he,dir⟩⟩
    obtain ⟨i,q,kind⟩ := dec
    refine ⟨i+j,trip_join q p,?_⟩
    intro h A same
    obtain ⟨av,hv⟩ := same _ _ _ _ _ q p rfl
    have bound := w h A (by
      intro x l r d e f g eq
      obtain ⟨ax,hx⟩ := same x _ _ _ _ (trip_join q f) g (by rw [add_assoc,eq])
      exact ⟨ax,by omega⟩)
    rcases kind with rfl|⟨e,he,dir⟩
    · have le := sum_le_sum (s:=E) (fun x _ => charge_mono (h:=h) (A:=A)
        (show h u ≤ h v by omega) x)
      omega
    have au := (same u _ _ _ _ (.nil _) (trip_join q p) (zero_add _)).1
    have le := charge_jump (h:=h) E he au av (by omega) dir
    omega

def PairCap (I : Finset Label) (P : Label → ℕ → V) (L : ℕ) :=
    ∀ x y s z, 0 < z → s+z < L → ∀ T ⊆ I,
      (∀ j ∈ T, P j s = x ∧ P j (s+z) = y) → T.card*z ≤ L

def On (h : V → ℕ) (P : Label → ℕ → V) (j : Label) (x : V) := P j (h x) = x

theorem charge_cap {h : V → ℕ} {I : Finset Label} {P : Label → ℕ → V} {L : ℕ}
    (cap : PairCap I P L) (bound : ∀ x, h x < L) (e : V × V) :
    ∑ j ∈ I, charge h (On h P j) 0 e ≤ L := by
  let T := I.filter (fun j => On h P j e.1 ∧ On h P j e.2)
  let z := max (h e.1) (h e.2) - min (h e.1) (h e.2)
  have eq : ∑ j ∈ I, charge h (On h P j) 0 e = T.card*z := by
    unfold T
    rw [← Nat.nsmul_eq_mul,← sum_const,sum_filter]
    simp [charge,z]
  rw [eq]
  have sub : T ⊆ I := filter_subset _ _
  by_cases hz : z = 0
  · simp [hz]
  have h1 := bound e.1
  have := bound e.2
  rcases le_total (h e.1) (h e.2) with le|le
  · have a : h e.1+z=h e.2 := by unfold z;omega
    apply cap e.1 e.2 (h e.1) z (by omega) (by omega) T sub
    intro j hj
    rw [a]
    exact (mem_filter.mp hj).2
  have a : h e.2+z=h e.1 := by unfold z;omega
  apply cap e.2 e.1 (h e.2) z (by omega) (by omega) T sub
  intro j hj
  rw [a]
  exact (mem_filter.mp hj).2.symm

theorem potential {h : V → ℕ} {I : Finset Label} {P : Label → ℕ → V} {L D : ℕ}
    (hl : 2 ≤ L) (bound : ∀ x, h x < L)
    (rg : ∀ j ∈ I, Rigid G (L-1) (P j) ∧ (∀ i < L, h (P j i) = i))
    (cap : PairCap I P L) (ext : Extensions G F E)
    (sol : ∀ u v c, Least G u v c → ∃ m ≤ D, Trip F u v c m) :
    I.card*(L-1) ≤ I.card*D + E.card*L := by
  have each (j) (hj : j ∈ I) :
      L-1 ≤ D + ∑ e ∈ E, charge h (On h P j) 0 e := by
    obtain ⟨⟨_,c,low,uniq⟩,level⟩ := rg j hj
    obtain ⟨m,hm,r⟩ := sol _ _ _ low
    obtain ⟨_,_,w⟩ := pay ext r
    have q := w h (On h P j) (by
      intro x i l a b p s eq
      obtain ⟨len,rfl⟩ := uniq x i l a b p s eq
      unfold On
      rw [level i (by omega),level 0 (by omega),zero_add]
      exact ⟨rfl,rfl⟩)
    rw [level (L-1) (by omega),level 0 (by omega)] at q
    omega
  have ht := sum_le_sum each
  rw [sum_add_distrib,sum_comm (s:=I) (t:=E)] at ht
  have hh := sum_le_sum (s:=E) (fun e _ => charge_cap cap bound e)
  simp [sum_const] at ht hh
  omega

end BH.Source
