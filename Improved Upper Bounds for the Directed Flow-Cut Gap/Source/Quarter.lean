import Source.Canonical
namespace Directed.Source
open Finset Witness
variable {V K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {G : V → V → Prop} {a b : V} {d : V → K} {l : List V} {U : Finset V}
  {ε : K} {h : ℕ}

omit [IsStrictOrderedRing K] in
theorem take_spaced {x : K} (k : ℕ) (h : Spaced d ε x l) : Spaced d ε x (l.take k) := by
  induction k generalizing l x with
  | zero => simp [Spaced]
  | succ k ih =>
    cases l with
    | nil => simp [Spaced]
    | cons a l => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem below {x : K} (he : 0<ε) {k : ℕ} (hk : k < l.length) (sp : Spaced d ε x l) :
    ∀ v ∈ l.take k, d v < 1 := by
  induction k generalizing l x with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons a l =>
      have m : k < l.length := Nat.lt_of_succ_lt_succ hk
      intro v hv
      rcases List.mem_cons.mp hv with rfl|t
      · cases l with
        | nil => simp at m
        | cons b l =>
          have g : d v+ε ≤ d b := sp.2.2.1
          have u : d b ≤ 1 := sp.2.2.2.1
          linarith
      exact ih m sp.2.2 v t

def Quarters [DecidableEq V] (l : List V) (q : Tile V h) :=
  ∃ len : l.length = 4*h,
    q.used = l.toFinset ∧ (∀ i, q.front i = l[i.val]'(by omega)) ∧
      ∀ i, q.back i = l[3*h+i.val]'(by omega)

def Origin [DecidableEq V] (G : V → V → Prop) (U : Finset V) (a b : V)
    (d : V → K) (ε : K) (q : Tile V h) :=
  ∃ l z, Simple G a b l ∧ (∀ x ∈ l, x ∈ U) ∧ z.Sublist l ∧ Spaced d ε 0 z ∧ (∀ x ∈ z, d x < 1) ∧ Quarters z q

/-- Strengthen Witness.extract by aligning both quarters with a single list of length 4h. -/
theorem quarters [DecidableEq V] (he : 0 < ε) (he' : ε ≤ 1)
    (hz : l.Nodup) (hr : l.Pairwise (Rel G U)) (hu : ∀ x ∈ l, x ∈ U)
    (hd : Spaced d ε 0 l) (hlen : l.length = 4*h) :
    ∃ q : Tile V h, Good (Rel G U) d ε q ∧ Quarters l q := by
  classical
  let A (i : Fin h) := l[i.val]'(by omega)
  let Z (i : Fin h) := l[3*h+i.val]'(by omega)
  refine ⟨⟨A,Z,l.toFinset⟩,?_,hlen,rfl,fun _ => rfl,fun _ => rfl⟩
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
    have hh := hd.width i.val (3*h+j.val) (by omega) (by omega) (by omega)
    change _ ≤ d (Z j) - d (A i)
    have hl : (h:K) ≤ (↑(3*h+j.val):K)-i.val := by
      rw [le_sub_iff_add_le]; exact_mod_cast (show h+i.val ≤ 3*h+j.val by omega)
    exact (mul_le_mul_of_nonneg_right hl he.le).trans (le_sub_iff_add_le.mpr (by
      rw [add_comm]; exact hh))
  · intro i j hij
    have hh := hd.width (3*h+i.val) (3*h+j.val) (by omega) (by omega) (by omega)
    rw [Nat.cast_add,Nat.cast_add,add_sub_add_left_eq_sub] at hh
    exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact hh)
  · change (l.toFinset.card:K)*ε ≤ 2
    rw [List.toFinset_card_of_nodup hz]
    linarith [hd.upper (by linarith)]
end Directed.Source
