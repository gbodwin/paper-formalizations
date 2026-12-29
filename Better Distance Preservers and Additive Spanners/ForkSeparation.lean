import ForkEvents
import ForcedArcs
namespace Better.Fork
open Finset Branch
variable {k : ℕ}

/-- On each edge joining an intermediate vertex to w, the forced
orientation is the reverse of the incoming occurrence used in the example. -/
theorem orientation_gap (hk : 2 ≤ k) (π : Scheme (graph k)) (j : Fin k) :
    Forced π (demands k) (w,a j) ∧ ¬ Forced π (demands k) (a j,w) := by
  have nope : ¬ Forced π (demands k) (a j,w) := by
    obtain ⟨_,τ,_,no,eq⟩ := optional π hk j
    rintro ⟨p,hp,h⟩
    exact no ((mem τ _).mpr ⟨p,hp,h τ (by rw [eq,full π])⟩)
  have hit : s(w,a j) ∈ overlay π (demands k) := by
    rw [full π]
    exact (graph k).mem_edgeSet.mpr (Or.inl rfl)
  obtain ⟨u,v,eq,h⟩ := (all_minimum π).force_orientation hit
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨h,nope⟩
  exact (nope h).elim

/-- The very same graph and undirected optimum support both event counts. -/
theorem separation (C k : ℕ) (hk : 40*C+2 ≤ k) :
    ∃ π ρ : Scheme (graph k), let P := demands k
      Minimum π P ∧ Minimum ρ P ∧ overlay π P = overlay ρ P ∧
      directed ρ P ⊆ directed π P ∧ (∀ p ∉ P, ρ p = π p) ∧
      (events ρ P).card ≤ 40*k ∧ 40*C*k < (events π P).card := by
  obtain ⟨_,src,hd,_,π,m,bad,_⟩ := obstruction C k hk
  obtain ⟨ρ,eq,sub,fixed,_,bound,_⟩ := retie m src hd
  rw [(sizes k).2.2,(sizes k).2.1] at bound bad
  exact ⟨π,ρ,m,all_minimum ρ,eq.symm,sub,fixed,by omega,by nlinarith⟩
end Better.Fork
