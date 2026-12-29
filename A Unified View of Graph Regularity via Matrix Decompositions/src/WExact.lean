import WSeek
import UniformRun
namespace GraphRegularity.Machine
open Algorithmic Algorithmic.Arithmetic Finset
variable {n : ℕ}

def entryMask (p : Fin n × Fin n) : Cut (Fin n) :=
  (fun i => decide (i = p.1),fun i => decide (i = p.2))

def entries (A : MatrixQ n) : Record n :=
  ⟨n*n,fun _ => 1,⟨A,fun i => entryMask (finProdFinEquiv.symm i),
    fun i => A (finProdFinEquiv.symm i)⟩⟩

theorem recordValid (v : Record n) : Valid (output v) :=
  ⟨fun i => RingHom.mem_fieldRange.mpr ⟨v.weights i,rfl⟩,
   fun i => RingHom.mem_fieldRange.mpr ⟨v.t.coef i,rfl⟩⟩

theorem entries_F (A : MatrixQ n) : (output (entries A)).F = pack A := by
  funext p
  change (∑ i : Fin (n*n), if inside (entryMask (finProdFinEquiv.symm i)) p then
    pack A (finProdFinEquiv.symm i) else 0) = _
  rw [Equiv.sum_comp (finProdFinEquiv (m:=n) (n:=n)).symm
    (fun y => if inside (entryMask y) p then pack A y else 0)]
  simp [inside,entryMask,← Prod.ext_iff]

theorem entries_R (A : MatrixQ n) : (output (entries A)).R (pack A) = 0 := by
  rw [Output.R,entries_F]
  funext p
  simp [full,output,entries,pack]

theorem entries_mass (A : MatrixQ n) : (output (entries A)).Bounded (norm₁ (pack A)) := by
  intro i
  have h := single_le_sum (s := univ) (f := fun p => |pack A p|)
    (fun p _ => abs_nonneg _) (mem_univ (finProdFinEquiv.symm i : Fin n × Fin n))
  simpa [output,entries,Appendix.vol,entryMask,norm₁,pack] using h

end GraphRegularity.Machine
