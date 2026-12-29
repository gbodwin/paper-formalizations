import PathDiscrepancy.ArcDrawing

/-! All-pairs normalized hereditary vertex and directed arc bounds. The first
witness is both planar and bipartite. The second is bipartite and uses
the unexpanded lattice for the sharper logarithmic dependence. -/
namespace PathDiscrepancy.Grid
open PathDiscrepancy.Grid.Dyadic
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem both_directed_rms (ext : RMS.LarsenSpectral.{0,0,_} R) (sam : Sampling R) (m : ℕ) :
    ∃ k ≥ 32, ArcExample R m k (enlargement k) True ∧
      ArcExample R m k 1 False := by
  obtain ⟨k,hk,⟨s⟩⟩ := sam (max m 32)
  have big : 32 ≤ k := by omega
  obtain ⟨h,l,_,capEq,_,_,exp,fac,lg⟩ := sample_data big s (le_refl (total k))
  have eq : h.L = 4*2^(k-2) := by
    rw [l, Dyadic.layers,show 4 = 2^2 by decide,← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ k)]
  have unit : 1 ≤ h.D := by rw [capEq]; have := (live big).2.1; omega
  have lo : m ≤ total k :=
    (show m ≤ k by omega).trans ((show k < 2^k from Nat.lt_two_pow_self).le.trans (logs big).1)
  obtain ⟨u,v⟩ := h.drawnArcs ext eq exp fac lg unit (logs big).1
  refine ⟨k,big,?_,?_⟩
  · obtain ⟨C,K,E,ψ,n,more⟩ := u
    exact ⟨C,K,E,ψ,lo.trans n,more⟩
  obtain ⟨C,K,E,ψ,n,more⟩ := v
  exact ⟨C,K,E,ψ,lo.trans n,more⟩

end PathDiscrepancy.Grid
