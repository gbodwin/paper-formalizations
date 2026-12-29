import Directed.Level
namespace Directed.Witness
open Finset
variable {V K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {G : V → V → Prop} {a b : V} {w d : V → K} {l : List V} {U : Finset V}
  {u ε B : K} {h : ℕ}

/-- Reachability when both vertices are still active. -/
def Rel (G : V → V → Prop) (U : Finset V) (x y : V) :=
  x ∈ U ∧ y ∈ U ∧ Can G U x y

theorem compose {x y z : V} (h : Rel G U x y) (k : Rel G U y z) : Rel G U x z :=
  ⟨h.1,k.2.1,h.2.2.join h.2.1 k.2.2⟩

theorem along (ht : Trace G a b l) (hl : ∀ x ∈ l, x ∈ U) :
    (∀ x ∈ l, Can G U a x) ∧ l.Pairwise (Rel G U) := by
  induction ht with
  | stay => simp
  | edge => simp
  | @step a b x l he _ ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp hl
    obtain ⟨hp,hr⟩ := ih ht
    rw [List.forall_mem_cons,List.pairwise_cons]
    exact ⟨⟨.edge he,fun y hy => .step he hx (hp y hy)⟩,
      fun y hy => ⟨hx,ht y hy,hp y hy⟩,hr⟩

theorem Spaced.width (hs : Spaced d ε u l) (i j : ℕ) (hi : i < l.length)
    (hj : j < l.length) (hle : i ≤ j) :
    d l[i] + ((j:K) - i)*ε ≤ d l[j] := by
  have start (l : List V) (b : K) (h : Spaced d ε b l) (j : ℕ) (hj : j < l.length) :
      b + (j:K)*ε ≤ d l[j] := by
    induction l generalizing j b with
    | nil => simp at hj
    | cons x l ih =>
      rw [Spaced] at h
      cases j with
      | zero => simpa using h.1
      | succ j =>
        have hh := ih _ h.2.2 j (by simpa using hj)
        rw [List.getElem_cons_succ,Nat.cast_succ]
        linarith [h.1]
  induction l generalizing i j u with
  | nil => simp at hi
  | cons x l ih =>
    rw [Spaced] at hs
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j =>
        have hh := start _ _ hs.2.2 j (by simpa using hj)
        simp only [List.getElem_cons_succ,List.getElem_cons_zero,Nat.cast_succ,Nat.cast_zero]
        linarith
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simpa only [List.getElem_cons_succ,Nat.cast_succ,add_sub_add_right_eq_sub] using
          ih hs.2.2 i j (by simpa using hi) (by simpa using hj) (by omega)

structure Tile (V : Type) (h : ℕ) where
  front : Fin h → V
  back : Fin h → V
  used : Finset V

structure Good (R : V → V → Prop) (d : V → K) (ε : K) (q : Tile V h) : Prop where
  front : Function.Injective q.front
  back : Function.Injective q.back
  first : ∀ i, q.front i ∈ q.used
  last : ∀ j, q.back j ∈ q.used
  order : ∀ i j, i ≤ j → R (q.back i) (q.back j)
  across : ∀ i j, R (q.front i) (q.back j)
  gap : ∀ i j, (h:K)*ε ≤ d (q.back j) - d (q.front i)
  sep : ∀ i j, i ≤ j → ((j.val:K) - i.val)*ε ≤ d (q.back j) - d (q.back i)
  size : (q.used.card:K) * ε ≤ 2

theorem extract [DecidableEq V] (he : 0 < ε) (he' : ε ≤ 1)
    (hz : l.Nodup) (hr : l.Pairwise (Rel G U)) (hu : ∀ x ∈ l, x ∈ U)
    (hd : Spaced d ε 0 l) (hlen : 3*h ≤ l.length) :
    ∃ q : Tile V h, Good (Rel G U) d ε q ∧ q.used = l.toFinset := by
  classical
  let A (i : Fin h) := l[i.val]'(by omega)
  let Z (i : Fin h) := l[2*h+i.val]'(by omega)
  refine ⟨⟨A,Z,l.toFinset⟩,?_,rfl⟩
  constructor
  · intro i j e
    exact Fin.ext (hz.getElem_inj_iff.mp e)
  · intro i j e
    exact Fin.ext (Nat.add_left_cancel (hz.getElem_inj_iff.mp e))
  · exact fun _ => List.mem_toFinset.mpr (List.getElem_mem ..)
  · exact fun _ => List.mem_toFinset.mpr (List.getElem_mem ..)
  · intro i j hij
    rcases hij.eq_or_lt with rfl | lt
    · have hx : Z i ∈ U := hu _ (List.getElem_mem ..)
      exact ⟨hx,hx,.refl _⟩
    · exact List.pairwise_iff_getElem.mp hr _ _ _ _ (Nat.add_lt_add_left lt _)
  · intro i j
    exact List.pairwise_iff_getElem.mp hr _ _ _ _ (by omega)
  · intro i j
    have hh := hd.width i.val (2*h+j.val) (by omega) (by omega) (by omega)
    change _ ≤ d (Z j) - d (A i)
    have hl : (h:K) ≤ (↑(2*h+j.val):K)-i.val := by
      rw [le_sub_iff_add_le]; exact_mod_cast (show h+i.val ≤ 2*h+j.val by omega)
    exact (mul_le_mul_of_nonneg_right hl he.le).trans (le_sub_iff_add_le.mpr (by
      rw [add_comm]; exact hh))
  · intro i j hij
    have hh := hd.width (2*h+i.val) (2*h+j.val) (by omega) (by omega) (by omega)
    rw [Nat.cast_add,Nat.cast_add,add_sub_add_left_eq_sub] at hh
    exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact hh)
  · change (l.toFinset.card:K)*ε ≤ 2
    rw [List.toFinset_card_of_nodup hz]
    linarith [hd.upper (by linarith)]
end Directed.Witness
