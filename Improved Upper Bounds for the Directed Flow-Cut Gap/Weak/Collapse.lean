import Weak.Opt
noncomputable section
namespace Directed.Grid
open Finset Adaptive
open scoped Classical
variable {L : ℕ} [NeZero L] {P : Finset (Pair (Node L))} {ρ : ℝ}

def trigger (x : Step (Node L)) := x.1 = key L ∧ 0 ≤ x.2 ∧ x.2 < 1/L
def next (x : Step (Node L)) := rem univ opt (dist arc opt) x

theorem onrow (v : Node L) (h : da v ≠ 0) :
    dist arc opt (key L) v = 0 ∧ opt (key L) v = 1/L := by
  have label := Program.metric_label (fun i : Node L => (limits i).2.2.1) sf
  have edge : arc (key L).1 v ∧ db v = 1 := by
    rcases v with i|⟨⟨i,j⟩⟩|w
    · simp [da] at h
    · have e : j.val = 0 := by by_contra ne; simp [da,ne] at h
      simp [arc,key,left,out,into,a,b,da,db,e,i.isLt.le]
    simp [da] at h
  rw [dist,opt,ite_eq_left rfl]
  exact ⟨le_antisymm (label.first v edge.1) (label.lo v),by simp [special,edge.2]⟩

theorem odds (k : key L ∈ P) (t : Trial P opt (dist arc opt)) :
    (P.card:ℝ)*t.law.prob trigger = 1/L := by
  have z := NeZero.pos L
  rw [Law.prob,t.iter,sum_eq_single (⟨key L,k⟩ : ↥P)]
  · let j : ↥P := ⟨key L,k⟩
    have u : 1/(L:ℝ) ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (by exact_mod_cast z) |>.trans (by norm_num)
    have m : min 1 (dist arc opt (key L) (cell 0 0)+opt (key L) (cell 0 0)) = 1/(L:ℝ) := by
      obtain ⟨a,b⟩ := onrow (cell (0:Fin L) 0) (by simp [da,cell])
      rw [a,b,zero_add,min_eq_right u]
    have eq := (t.cuts j).exactLaw 0 (1/L) (mem_insert_self ..)
      (mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨cell 0 0,mem_univ _,m⟩)))
    simp only [sub_zero,max_eq_right (by positivity : (0:ℝ) ≤ 1/L)] at eq
    simpa [trigger,j] using eq
  · intro j _ h
    have ne : j.val ≠ key L := fun e => h (Subtype.ext e)
    simp [trigger,ne]
  simp

local instance eqNodes : DecidableEq (Node L) := order.toDecidableEq

theorem collapse {x : Step (Node L)} (h : trigger x) :
    W (tail P x) (next x) opt = 0 := by
  obtain ⟨e,l,u⟩ := h
  apply sum_eq_zero
  intro j hj
  have ne := (mem_erase.mp hj).1
  rw [e] at ne
  apply sum_eq_zero
  intro v hv
  have f : da v = 0 := by
    by_contra n
    obtain ⟨a,b⟩ := onrow v n
    apply (mem_sdiff.mp hv).2
    rw [loss,e]
    exact mem_filter.mpr ⟨mem_univ _,by rw [a,b,zero_add]; exact ⟨l,u⟩⟩
  rw [opt,ite_eq_right ne]
  split <;> simp [common,f]

theorem locked (sub : P ⊆ pairs L) (pos : 0 < ρ) {x : Step (Node L)} (h : trigger x)
    {k Z} (trace : Direct.History arc ρ (tail P x) (next x) opt (4*(1/L)) k Z) : k=0 :=
  Direct.frozen trace ((optimal sub).valid.shrink (erase_subset ..) sdiff_subset) pos (collapse h)
end Directed.Grid
