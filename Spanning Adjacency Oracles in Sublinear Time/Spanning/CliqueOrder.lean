import Spanning.CliqueInput
import Spanning.TraceFix

namespace Spanning.Lower
open Finset
variable {n : ℕ}
abbrev Labels (n : ℕ) := Equiv.Perm (Vertex n)

def half (S : Finset (Vertex n)) (σ : Labels n) : Finset (Vertex n) :=
  S.image σ

theorem half_side (S : Finset (Vertex n)) (σ : Labels n) (x : Vertex n) :
    side (half S σ) x = side S (σ.symm x) := by
  have m : x ∈ half S σ ↔ σ.symm x ∈ S := by
    rw [half,mem_image]
    constructor
    · rintro ⟨z,h,rfl⟩
      simpa using h
    · exact fun h => ⟨_,h,σ.apply_symm_apply x⟩
  simp [side,m]

/-- Relabel both cliques and the entries of each list. The order within
each list comes from the initial input, independently of the labels. -/
noncomputable def ordered (S : Finset (Vertex n)) (σ : Labels n) : Input n where
  graph := cliqueGraph (half S σ)
  simple := fun _ h => (mem_filter.mp h).2.1
  neighbors x := ((cliques S).neighbors (σ.symm x)).map σ
  unique x := ((cliques S).unique _).map σ.injective
  exactList x y := by
    rw [List.mem_map,clique_key,half_side,half_side]
    constructor
    · rintro ⟨z,m,rfl⟩
      rw [(cliques S).exactList] at m
      obtain ⟨a,b⟩ := (clique_key S _ _).mp m
      rw [Equiv.symm_apply_apply]
      exact ⟨fun e => a (by rw [e,Equiv.symm_apply_apply]),b⟩
    · rintro ⟨a,b⟩
      refine ⟨σ.symm y,?_,σ.apply_symm_apply y⟩
      rw [(cliques S).exactList]
      exact (clique_key S _ _).mpr ⟨fun e => a (σ.symm.injective e),b⟩

theorem order_agrees (S : Finset (Vertex n)) (σ τ : Labels n) (p : Probe n)
    (same : ∀ u ∈ p.touches (ordered S σ), τ.symm u = σ.symm u) :
    (ordered S τ).reply p = (ordered S σ).reply p := by
  cases p with
  | degree u =>
    have a := same u (by simp [Probe.touches])
    simp only [Input.reply,Input.degree,ordered,List.length_map,a]
  | matrix u v =>
    have a := same u (by simp [Probe.touches])
    have b := same v (by simp [Probe.touches])
    simp only [Input.reply,Input.adj,ordered,clique_key,half_side,a,b]
  | entry u j =>
    have a := same u (by cases h : (ordered S σ).entry u j <;> simp [Probe.touches,h])
    have fix (v : Vertex n) (m : v ∈ (Probe.entry u j).touches (ordered S σ)) :
        τ (σ.symm v) = v := by rw [← same v m,Equiv.apply_symm_apply]
    have e := entry_fixed (ordered S σ) u j (fun v => τ (σ.symm v)) fix
    have k : (ordered S τ).entry u j = (ordered S σ).entry u j := by
      rw [← e]
      simp only [Input.entry,ordered,List.getElem?_map,a,Option.map_map]
      congr 1
      funext v
      simp
    simp only [Input.reply,k]

end Spanning.Lower
