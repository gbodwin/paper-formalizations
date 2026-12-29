import Review87.Trees
import Spanning.OutputThree
import Spanning.Paint
import Mathlib.Data.Fintype.EquivFin

/-! A counterexample to strict little-o time for the printed sampling
width at r=√n. This is a lower bound on the specified saturated row
scan, not on all algorithms achieving the stated soft size. -/
namespace Spanning.Review87.Saturation
open Finset Color
variable {n b d : ℕ}

def blocks (e : Fin b × Fin d ≃ Vertex n) : Graph (Vertex n) :=
  univ.filter fun a => a.1 < a.2 ∧ (e.symm a.1).1 = (e.symm a.2).1

theorem simple (e : Fin b × Fin d ≃ Vertex n) : Simple (blocks e) :=
  fun _ h => (mem_filter.mp h).2.1

theorem size (e : Fin b × Fin d ≃ Vertex n) (v : Vertex n) :
    deg (blocks e) v = d-1 := by
  let f := fun i : Fin d => e ((e.symm v).1,i)
  have inj : Function.Injective f := by
    intro i j h
    exact congrArg Prod.snd (e.injective h)
  have fv : f (e.symm v).2 = v := by simp [f]
  have q : (univ.filter fun w => Link (blocks e) v w) =
      (univ.erase (e.symm v).2).image f := by
    ext w
    simp only [mem_filter,mem_univ,true_and,Link,blocks,mem_image,mem_erase,and_true]
    constructor
    · intro a
      have h : v ≠ w ∧ (e.symm v).1 = (e.symm w).1 := by
        rcases a with ⟨l,k⟩|⟨l,k⟩
        · exact ⟨ne_of_lt l,k⟩
        · exact ⟨(ne_of_lt l).symm,k.symm⟩
      refine ⟨(e.symm w).2,fun bad => h.1 (e.symm.injective (Prod.ext h.2 bad.symm)),?_⟩
      simp [f,h.2]
    · rintro ⟨i,ne,rfl⟩
      have neq : f i ≠ v := fun h => ne (inj (h.trans fv.symm))
      rcases lt_or_gt_of_ne neq with l|l
      · exact .inr ⟨l,by simp [f]⟩
      · exact .inl ⟨l,by simp [f]⟩
  unfold deg
  rw [q,card_image_of_injective _ inj,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

def scan (I : Input n) (r : ℕ) :=
  ∑ v, min (deg I.graph v) (samples n 1 r)

/-- Let R=t·2^t. Take 2^t disjoint cliques of order tR.
Thus n=R², D/√n≥t−1 and the row sample spends 2m probes. -/
theorem obstruction (t : ℕ) (ht : 2 ≤ t) :
    let R := t*2^t
    let n := R^2
    let D := t*R-1
    t ≤ R ∧ (t-1)*R ≤ D ∧ R ≤ D ∧ D ≤ samples n 1 R ∧
      ∃ I : Input n, (∀ v, deg I.graph v = D) ∧ scan I R = 2*I.graph.card := by
  intro R n D
  have rt : t ≤ R := Nat.le_mul_of_pos_right _ (by positivity)
  have rp : 1 ≤ R := by omega
  have dr : (t-1)*R ≤ D := by
    rw [Nat.sub_mul,one_mul]
    unfold D
    omega
  have db : R ≤ D := (Nat.le_mul_of_pos_left R (by omega : 0 < t-1)).trans dr
  have z : 2^t ≤ R := Nat.le_mul_of_pos_left _ (by omega)
  have lg : t < Nat.clog 2 n := by
    rw [Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
    unfold n
    nlinarith
  have sat : D ≤ samples n 1 R := by
    unfold D samples
    rw [one_mul,mul_comm t]
    exact (Nat.sub_le ..).trans (Nat.mul_le_mul_left _ (by omega))
  have e : Nonempty (Fin (2^t) × Fin (t*R) ≃ Vertex n) := by
    apply Fintype.card_eq.mp
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    unfold n R
    ring
  obtain ⟨E⟩ := e
  let I := Trees.rowOrder (blocks E) (simple E)
  have eq (v : Vertex n) : deg I.graph v = D := size E v
  refine ⟨rt,dr,db,sat,I,eq,?_⟩
  rw [← Scan.average_input,scan,Scan.volume]
  exact sum_congr rfl (fun v _ => min_eq_left ((eq v).le.trans sat))

/-- The shortcut for D²≤n cannot fire on the tail of this family. -/
theorem above_cutoff (t : ℕ) (ht : 3 ≤ t) :
    let R := t*2^t
    let D := t*R-1
    R^2 < D^2 ∧ (t-1)*R ≤ D ∧
      ∃ I : Input (R^2), (∀ v, deg I.graph v = D) ∧ scan I R = 2*I.graph.card := by
  intro R D
  obtain ⟨a,b,_,_,g⟩ := obstruction t (by omega)
  have h : 2*R ≤ D := (Nat.mul_le_mul_right R (by omega : 2 ≤ t-1)).trans b
  have z : t ≤ R := a
  exact ⟨by nlinarith,b,g⟩

end Spanning.Review87.Saturation
