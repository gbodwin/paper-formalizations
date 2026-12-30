import Main53
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Sum
set_option autoImplicit false
open Hierarchy Hierarchy.High Hierarchy.Upper Terminal Finset
open scoped Classical
noncomputable section
namespace Ring56
variable {γ n m : ℕ} {V X Y : Type} {G : Graph V} {H : Graph X} {U : Finset V}

variable {W : Finset V}
theorem further (h : Tall G γ) (d : Thick G W) (n : ℕ) (hn : n ≤ 2*γ+1) (x : V) (m : x ∈ W) :
    ∃ y, ∃ p : G.simple.Walk y x, p.IsPath ∧ p.length = n ∧ ∀ u ∈ p.support, u ∈ W := by
  induction n with
  | zero => exact ⟨x,.nil,by simp [m]⟩
  | succ n ih =>
    obtain ⟨y,p,hp,lp,inc⟩ := ih (by omega)
    obtain ⟨z,mz,e,ne⟩ := d y (inc y (by simp)) (p.getVert 1)
    have a : G.simple.Adj y z := e
    have hz : z ∉ p.support := by
      intro m
      have len := p.length_takeUntil_le_length m
      have l : a.toWalk.length = 1 := rfl
      have eq : p.takeUntil z m = a.toWalk :=
        by
          by_contra e
          obtain ⟨_,_,_,w,c,t⟩ := (hp.takeUntil m).exists_isCycle_length_le_add_of_ne
            (show a.toWalk.IsPath by simp [a.ne]) e
          have : 2*γ+2≤w.length := by exact_mod_cast le_trans h c.egirth_le_length
          omega
      have u := p.getVert_length_takeUntil m
      rw [eq,l] at u
      exact ne u.symm
    refine ⟨z,.cons a.symm p,hp.cons hz,by simp [lp],?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|k
    · exact mz
    exact inc u k

theorem atLeast (h : Tall G γ) (d : Thick G W) (m : W.Nonempty) :
    (2*γ+2) ≤ W.card := by
  obtain ⟨x,m⟩ := m
  obtain ⟨y,p,hp,l,inc⟩ := further h d _ le_rfl x m
  have i : p.support.toFinset ⊆ W := fun _ u => inc _ (List.mem_toFinset.mp u)
  change 2*γ+1 < W.card
  simpa [List.toFinset_card_of_nodup hp.support_nodup,l] using card_le_card i

theorem tall_of_lower (bound : ∀ W : Finset V, Thick G W → W.Nonempty → (2*γ+2) ≤ W.card) :
    Tall G γ := by
  apply SimpleGraph.le_egirth.mpr
  intro x p hp
  let W := (range p.length).image p.getVert
  have n := hp.three_le_length
  have mem (i : ℕ) (hi : i ≤ p.length) : p.getVert i ∈ W := by
    by_cases e : i = p.length
    · subst i; rw [SimpleGraph.Walk.getVert_length]
      exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
    exact mem_image_of_mem _ (mem_range.mpr (by omega))
  have d : Thick G W := by
    intro y m a
    obtain ⟨i,mi,rfl⟩ := mem_image.mp m
    have hi := mem_range.mp mi
    by_cases e : p.getVert (i+1) = a
    · cases i with
      | zero =>
        refine ⟨_,mem (p.length-1) (by omega),?_,?_⟩
        · have t := p.adj_getVert_succ (show p.length-1 < p.length by omega)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ p.length),SimpleGraph.Walk.getVert_length] at t
          rw [SimpleGraph.Walk.getVert_zero]
          exact t.symm
        · intro eq
          have := hp.getVert_injOn' (show p.length-1 ≤ p.length-1 from le_rfl)
            (show 1 ≤ p.length-1 by omega) (eq.trans e.symm)
          omega
      | succ i =>
        refine ⟨_,mem i (by omega),(p.adj_getVert_succ (show i < p.length by omega)).symm,?_⟩
        intro eq
        by_cases k : i+1+1 = p.length
        · rw [k,SimpleGraph.Walk.getVert_length] at e
          have ne : p.getVert i = p.getVert 0 := by simpa using eq.trans e.symm
          have := hp.getVert_injOn' (show i ≤ p.length-1 by omega) (show 0 ≤ p.length-1 by omega) ne
          omega
        have := hp.getVert_injOn' (show i ≤ p.length-1 by omega)
          (show i+1+1 ≤ p.length-1 by omega) (eq.trans e.symm)
        omega
    exact ⟨_,mem _ hi,p.adj_getVert_succ hi,e⟩
  have b := (bound W d ⟨_,mem 0 (by omega)⟩).trans
    (show W.card ≤ p.length from card_image_le.trans (card_range _).le)
  exact_mod_cast b

end Ring56
end
