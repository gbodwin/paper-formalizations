import VFTEmulators.BitCost
namespace VFTEmulators.Dual
open Finset
variable {V : Type} (C : V × V → ℕ)

/-- The dummy token follows the last interval. Padding words also return
the dummy. Each step reads one table entry and, on a miss, subtracts it. -/
def unrank : List (V × V) → ℕ → Token C × ℕ
  | [], _ => (none,1)
  | p::ps, j =>
    if h : j < C p then (some ⟨p,⟨j,h⟩⟩,4)
    else
      let r := unrank ps (j-C p)
      (r.1,r.2+4)

theorem unrank_work (ps : List (V × V)) (j : ℕ) :
    (unrank C ps j).2 ≤ 4*ps.length+1 := by
  induction ps generalizing j with
  | nil => simp [unrank]
  | cons p ps ih =>
    have le := ih (j-C p)
    rw [unrank,List.length_cons]
    split <;> simp only <;> omega

theorem padding_word (ps : List (V × V)) {j : ℕ} (h : (ps.map C).sum ≤ j) :
    (unrank C ps j).1 = none := by
  induction ps generalizing j with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons] at h
    rw [unrank,dite_eq_right (by omega)]
    exact ih (by omega)

theorem interval (ps : List (V × V)) (p : V × V) (a : Fin (C p)) (h : p ∈ ps) :
    ∃ j < (ps.map C).sum, (unrank C ps j).1 = some ⟨p,a⟩ := by
  induction ps with
  | nil => contradiction
  | cons q ps ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with eq|mem
    · subst q
      exact ⟨a.val,by omega,by rw [unrank,dite_eq_left a.isLt]⟩
    obtain ⟨j,l,r⟩ := ih mem
    refine ⟨C q+j,by omega,?_⟩
    rw [unrank,dite_eq_right (by omega)]
    simpa only [Nat.add_sub_cancel_left] using (show (unrank C ps (C q+j-C q)).1 = some ⟨p,a⟩ by
      rw [Nat.add_sub_cancel_left];exact r)

noncomputable section
variable [DecidableEq V] [Fintype V]
local notation "N" => Fintype.card V
local notation "M" => Fintype.card (Token C)

def scanWord (j : ℕ) := unrank C ((univ : Finset (V × V)).toList) j

omit [DecidableEq V] in
theorem scan_bound (j : ℕ) : (scanWord C j).2 ≤ 4*(N*N)+1 := by
  simpa [scanWord] using unrank_work C ((univ : Finset (V × V)).toList) j

def orderedWord (j : Fin (Fintype.card (Token C))) := (scanWord C j.val).1

omit [DecidableEq V] in
theorem order_bijective : Function.Bijective (orderedWord C) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,Fintype.card_fin _⟩
  have size : M = (((univ : Finset (V × V)).toList).map C).sum+1 := by rw [pool_size,sum_map_toList]
  rintro (_|⟨p,a⟩)
  · exact ⟨⟨(((univ : Finset (V × V)).toList).map C).sum,by omega⟩,padding_word C ((univ : Finset (V × V)).toList) le_rfl⟩
  obtain ⟨j,l,e⟩ := interval C ((univ : Finset (V × V)).toList) p a (by simp)
  exact ⟨⟨j,by omega⟩,e⟩

def tableOrder : Order C := (Equiv.ofBijective (orderedWord C) (order_bijective C)).symm

omit [DecidableEq V] in
theorem scan_word (z : Word C) :
    readWord (tableOrder C) z = (scanWord C z.val).1 := by
  unfold readWord
  split
  · rfl
  rename_i h
  have size : M = (((univ : Finset (V × V)).toList).map C).sum+1 := by rw [pool_size,sum_map_toList]
  exact (padding_word C ((univ : Finset (V × V)).toList) (j := z.val) (by omega)).symm

def tableOutput (H : Graph V) (T r : ℕ) (a : BitTape C T r) :=
  augment H (b := 2*batch C T) (r := r) (fun i => (scanWord C (a i).val).1)

theorem output_eq (H : Graph V) (T r : ℕ) (a : BitTape C T r) :
    output H (tableOrder C) T r a = tableOutput C H T r a := by
  unfold output tableOutput
  congr 1
  funext i
  exact scan_word C _
end
end VFTEmulators.Dual
