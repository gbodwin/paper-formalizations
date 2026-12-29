import Replay
namespace Layer
open MLWAS MLWAS.Spending Finset
open scoped Classical
noncomputable section
variable {l : ℕ} {x y : V l}

theorem endpoint (hx : x ∈ terms l) : level x = 0 ∨ level x = 4*l := by
  rcases mem_union.mp hx with m|m
  · obtain ⟨a,_,rfl⟩ := mem_image.mp m
    exact Or.inl rfl
  obtain ⟨a,_,rfl⟩ := mem_image.mp m
  exact Or.inr rfl

theorem two_edges (hl : 2 ≤ l) (J : Edges (V l)) : Small (graph l) (terms l) J 2 := by
  intro x hx y hy ne _
  have a := endpoint hx
  have b := endpoint hy
  have z : level (none : V l) = 2*l := rfl
  by_cases same : level x = level y
  · have e : s(x,y) ∈ (graph l).E := by
      apply has ne <;> rw [valueW,thick,gap] <;> split <;> omega
    let F : Edges (V l) := {s(x,y)}
    refine ⟨(graph l).w s(x,y)+0,F,singleton_subset_iff.mpr e,
      .cons (.nil _),?_,(card_le_card sdiff_subset).trans (by simp [F])⟩
    intro d w
    cases w with
    | nil => contradiction
    | @cons x t y k m _ =>
      have p := ((graph l).bounds _ m).1
      rw [valueW] at p
      rw [valueW,valueW]
      unfold thick gap at *
      split_ifs at * <;> omega
  have ex : s(x,none) ∈ (graph l).E := by
    apply has (by rintro rfl; omega) <;> rw [valueW,thick,gap] <;> split <;> omega
  have ey : s(none,y) ∈ (graph l).E := by
    apply has (by intro h; rw [h] at z; omega) <;> rw [valueW,thick,gap] <;> split <;> omega
  let F : Edges (V l) := {s(x,none),s(none,y)}
  refine ⟨_,F,insert_subset ex (singleton_subset_iff.mpr ey),
    .cons (b:=none) (.cons (.nil _)),?_,?_⟩
  · intro d w
    have u := lipschitz w
    have v := lipschitz w.rev
    have m := ((graph l).bounds _ ex).2
    have n := ((graph l).bounds _ ey).2
    change (graph l).w s(x,none) ≤ 2*l at m
    change (graph l).w s(none,y) ≤ 2*l at n
    omega
  exact (card_le_card sdiff_subset).trans ((card_insert_le ..).trans (by simp))

/-- Same printed threshold, graph, clustering, seed and terminal set. -/
theorem contrasting_runs (c N : ℕ) :
    ∃ l : ℕ, 2 ≤ l ∧ N ≤ Fintype.card (V l) ∧
      ∃ H K M, Phase (graph l) (printed (graph l) (terms l)) univ (family l) H ∧
      Process (graph l) (family l) H (requests (terms l)) K ∧
      Process (graph l) (family l) H (requests (terms l)) M ∧
      Spans (graph l) K (2*(graph l).W) (terms l) ∧
      Spans (graph l) M (2*(graph l).W) (terms l) ∧
      (c:ℝ)*Fintype.card (V l)*(graph l).W*Real.sqrt (terms l).card < K.card ∧
      (M.card:ℝ) ≤ 24*Fintype.card (V l)*Real.sqrt (((terms l).card:ℝ)*(graph l).W) := by
  obtain ⟨l,hl,n,H,K,p,k,big⟩ := not_uniform c N
  have ht : 0 < printed (graph l) (terms l) := by
    rw [threshold]
    have : 0 < l := by omega
    positivity
  obtain ⟨_,_,ok,_⟩ := original ht p k
  obtain ⟨M,q,r,u⟩ := tie_bound ht p (two_edges hl H) (by decide)
  exact ⟨l,hl,n,H,K,M,p,k,q,ok,r,big,by push_cast at u; linarith only [u]⟩
end
end Layer
