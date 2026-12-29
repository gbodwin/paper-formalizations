import PathDiscrepancy.Normalized
import PathDiscrepancy.Keys

/-! Scope diagnostic for §8. The two orientations of one edge of K_n.
The same restriction gives mass 1 on one row, 2 on n² rows. -/
namespace PathDiscrepancy.RMS
open Finset
variable {V : Type*} [DecidableEq V]

def direct (e : V × V) : Finset (Sym2 V) := if e.1 = e.2 then ∅ else {Edges.key e}

theorem hit (a b : V) (h : a ≠ b) (e : V × V) (c : Sym2 V → Bool) :
    (linearAnswer {s(a,b)} (direct e) c).natAbs^2 =
      if e = (a,b) ∨ e = (b,a) then 1 else 0 := by
  obtain ⟨x,y⟩ := e
  by_cases eq : x = y
  · subst y
    simp [direct,linearAnswer,incidence]
    grind
  cases z : c s(a,b) <;> simp [linearAnswer,incidence,sign,direct,Edges.key,eq,z] <;> split_ifs <;> simp_all <;> grind

theorem dilution (U : Finset V) (a b : V) (ha : a ∈ U) (hb : b ∈ U) (h : a ≠ b)
    (c : Sym2 V → Bool) :
    squares {(a,b)} direct {s(a,b)} c = 1 ∧
    squares (U ×ˢ U) direct {s(a,b)} c = 2 ∧ (U ×ˢ U).card = U.card^2 := by
  have inside : ({(a,b),(b,a)} : Finset (V × V)) ⊆ U ×ˢ U := by
    intro e m
    simp at m
    rcases m with rfl|rfl <;> simp [ha,hb]
  have eq : ((U ×ˢ U).filter (fun e => e = (a,b) ∨ e = (b,a))) = {(a,b),(b,a)} := by
    ext e
    simp only [mem_filter,mem_insert,mem_singleton]
    exact and_iff_right_of_imp (fun m => inside (by simpa using m))
  refine ⟨by rw [squares,sum_singleton,hit a b h,ite_eq_left (.inl rfl)],?_,by rw [card_product,pow_two]⟩
  simp only [squares,hit a b h,← sum_filter,eq]
  simp [h]

end PathDiscrepancy.RMS
