import VFTEmulators.QuotaTree
namespace VFTEmulators.Aggregate
open Finset Record
noncomputable section
open scoped Classical ENNReal
variable {V B : Type} [DecidableEq V] [DecidableEq B]
    {k d f : ℕ} {G : Graph B} {π : B → V} {ρ : Sym2 B → ℕ}
    {F : Sym2 B → Finset V} {P : Sym2 B → Fin k → Finset (Finset V)}
    {input : Graph V} {W : Sym2 V → ℝ≥0∞} {preH : Sym2 B → Graph V}

variable [Fintype V] [Fintype B]
local notation "N" => Fintype.card V
theorem obtainMany (c : Fin d) (hk : 0 < k) (hd : 4*f ≤ d)
    (hg : LoopFree G) (hw : Set.InjOn ρ ↑G)
    (buckets : 32*k*d*Fintype.card B ≤ 2*G.card+32*k*d*N)
    (record : GreedyRecord G π ρ F f k input W preH)
    (two : ∀ e ∈ G, (parents π e).card = 2)
    (nodes : ∀ e ∈ G, ∀ j, ∀ S ∈ P e j, S.card = 2+j.val)
    (budget : ∀ j, 16*k^2*(∑ e ∈ G, (P e j).card) ≤ G.card*d^j.val)
    (high : 16*k*d*N ≤ G.card) :
    ∃ T : Finset (List (Sym2 B)), N*d^k ≤ T.card ∧
      ∀ p ∈ T, SALA G π ρ F k p ∧ clearOf π P p := by
  obtain ⟨J,sub,big,few⟩ := prune hk (Nat.zero_le _ |>.trans_lt c.isLt) budget
  have b : 4*k*d*Fintype.card B ≤ J.card := by nlinarith only [high,big,buckets]
  have many : 4*N*d ≤ J.card := by
    have z : 1*d*N ≤ k*d*N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
    nlinarith only [z,high,big]
  have r : GreedyRecord J π ρ F f k input W preH :=
    ⟨fun _ h => record.witness _ (sub h),fun _ h => record.input_edge _ (sub h),
      fun _ h _ l => record.earlier _ (sub h) _ (sub l)⟩
  have clean : CleanBounds J π F P f d := by
    refine ⟨fun _ h => two _ (sub h), fun _ h => (r.witness _ h).1,?_,few,?_⟩
    · intro e he
      obtain ⟨_,u,v,_⟩ := r.witness e he
      exact disjoint_left.mpr fun _ m hm =>
        (mem_insert.mp hm).elim (fun eq => u (by unfold leftEnd; rwa [← eq]))
          (fun t => v (by unfold rightEnd; rwa [← mem_singleton.mp t]))
    intro e he j S hs
    rw [two e (sub he)]
    exact nodes e (sub he) j S hs
  obtain ⟨T,lo,all⟩ := clearCount c hk hd clean (fun x y h => hg x y (sub h))
    (fun _ a _ z => hw (sub a) (sub z)) b many r
  refine ⟨T,lo,?_⟩
  intro p hp
  obtain ⟨⟨⟨e,x,a⟩,s,t⟩,cl⟩ := all p hp
  exact ⟨⟨⟨e,x,a.mono sub⟩,s,t⟩,cl⟩
end
end VFTEmulators.Aggregate
