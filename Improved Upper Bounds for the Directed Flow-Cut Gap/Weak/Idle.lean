import Weak.Collapse
noncomputable section
namespace Directed.Grid
open Finset Adaptive
open scoped Classical
variable {L : ℕ} [NeZero L] {ρ : ℝ}
attribute [local instance] eqNodes

def idle (L : ℕ) : Pair (Node L) := (right none,left none)
def rest (L : ℕ) := (pairs L).erase (idle L)

omit [NeZero L] in
theorem noIdle {S} : ¬ Can arc S (idle L).1 (idle L).2 := by
  intro p
  rcases ends p with h|h
  · simp [idle,left,right] at h
  exact h.1

theorem imem : idle L ∈ pairs L := by
  have pos := NeZero.pos L
  exact demand (x:=(idle L).1) (y:=(idle L).2) (fun _ => 0)
    (fun _ h => (noIdle h).elim) (fun _ => by positivity)

omit [NeZero L] in
theorem nextIdle {x : Step (Node L)} (h : x.1 = idle L) :
    tail (pairs L) x = rest L ∧ next x = univ := by
  refine ⟨by rw [tail,h]; rfl,?_⟩
  have e : opt (idle L) = fun _ => 0 := by
    rw [opt,ite_eq_right (by simp [idle,key,left,right]),ite_eq_right noIdle]
  rw [next,rem,loss,h,e]
  ext v
  simp [Witness.hit]

theorem firstOdds (t : Trial (pairs L) opt (dist arc opt)) :
    ((pairs L).card:ℝ)*t.law.prob (fun x => x.1 = idle L) = 1 := by
  rw [Law.prob,t.iter,sum_eq_single (⟨idle L,imem⟩ : ↥(pairs L))]
  · simp
  · intro j _ h
    have ne : j.val ≠ idle L := fun e => h (Subtype.ext e)
    simp [ne]
  simp

theorem remains : key L ∈ rest L ∧ dense (rest L) ∧ rest L ⊆ pairs L := by
  refine ⟨mem_erase.mpr ⟨by simp [key,idle,left,right],kmem⟩,fun i j => ?_,erase_subset ..⟩
  exact mem_erase.mpr ⟨by simp [heavy,idle,left,right],hmem _ _⟩

theorem stay (h : 1 ≤ ρ) :
    Update arc ρ (rest L) univ opt (4*(1/L)) opt (4*(1/L)) := by
  have z := NeZero.pos L
  have v := (optimal (L:=L) remains.2.2).valid
  obtain ⟨y,m⟩ := exists_min v (by positivity)
  apply Update.stay m
  have low : W (rest L) univ opt ≤ W (rest L) univ y := by
    apply sum_le_sum
    intro p hp
    have nn := m.valid.nn ⟨p,hp⟩
    have far := m.valid.far ⟨p,hp⟩
    change Far arc (y p) p.1 p.2 at far
    unfold opt
    split
    next he => subst p; rw [bills.2]; exact Grid.low _ nn far
    split
    next c => rw [bills.1]; exact far _ c
    simp only [sum_const_zero]
    exact sum_nonneg fun i _ => nn _
  exact low.trans (le_mul_of_one_le_left (W_nn m.valid) h)
end Directed.Grid
