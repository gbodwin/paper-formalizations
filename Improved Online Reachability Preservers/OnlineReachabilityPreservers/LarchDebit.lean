import OnlineReachabilityPreservers.LarchDrop

/-! Each edge gives one fee for every other vertex that can remove it. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Larch
open Finset
variable {V : Type*} [DecidableEq V] {A : Finset V} {F : Finset (Finset V)}

def star (F : Finset (Finset V)) (v : V) := F.filter (v ∈ ·)
def avoid (F : Finset (Finset V)) (v : V) := F.filter (v ∉ ·)

theorem local_drop (F : Finset (Finset V)) (v x : V) :
    score (star F v) + ∑ e ∈ star F v, (if x ∈ e then fee (star F v) e else 0) ≤
    score (star (avoid F x) v) := by
  rw [← sum_filter]
  have sub : star (avoid F x) v ⊆ star F v := by
    intro e he
    simp only [star,avoid,mem_filter] at *
    exact ⟨he.1.1,he.2⟩
  have eq : (star F v).filter (x ∈ ·) = star F v \ star (avoid F x) v := by
    ext e
    simp only [star,avoid,mem_filter,mem_sdiff]
    tauto
  rw [eq]
  exact drop sub

theorem charge (inside : ∀ e ∈ F, e ⊆ A) (v : V) :
    (∑ x ∈ A.erase v, ∑ e ∈ star F v, (if x ∈ e then fee (star F v) e else 0)) =
      ∑ e ∈ star F v, (w e : ℝ) * fee (star F v) e := by
  rw [sum_comm]
  refine sum_congr rfl fun e m => ?_
  obtain ⟨on,hit⟩ := mem_filter.mp m
  have eq : (A.erase v).filter (· ∈ e) = e.erase v := by
    ext a
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,inside e on h.2⟩,h.2⟩⟩
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,card_erase_of_mem hit,w]

theorem row_sum (inside : ∀ e ∈ F, e ⊆ A) {v : V} (m : v ∈ A) :
    (A.card : ℝ) * score (star F v) ≤
      (∑ x ∈ A.erase v, score (star (avoid F x) v)) + (if star F v = ∅ then 1 else 0) := by
  have h := sum_le_sum (s := A.erase v) (fun x _ => local_drop F v x)
  rw [sum_add_distrib,charge inside,sum_const,nsmul_eq_mul] at h
  rw [← card_erase_add_one m,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  linarith [balance (star F v)]

end OnlineReachabilityPreservers.Larch
