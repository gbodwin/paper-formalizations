import VFTEmulators.LocalOutput

namespace VFTEmulators.Record
open Finset
noncomputable section
open scoped Classical ENNReal
variable {V B : Type} [DecidableEq V] [DecidableEq B]
    {k d f q : ℕ} {G : Graph B} {π : B → V} {ρ : Sym2 B → ℕ}
    {F : Sym2 B → Finset V} {P : Sym2 B → Fin k → Finset (Finset V)}
    {input : Graph V} {W : Sym2 V → ℝ≥0∞} {preH : Sym2 B → Graph V}

omit [DecidableEq V] in
theorem prune (hk : 0 < k) (hd : 0 < d)
    (budget : ∀ j, 16*k^2*(∑ e ∈ G, (P e j).card) ≤ G.card*d^j.val) :
    ∃ J ⊆ G, 3*G.card ≤ 4*J.card ∧ ∀ e ∈ J, ∀ j, 4*k*(P e j).card ≤ d^j.val := by
  let bad (j : Fin k) := G.filter fun e => d^j.val < 4*k*(P e j).card
  have few (j : Fin k) : 4*k*(bad j).card ≤ G.card := by
    have s : (bad j).card*d^j.val ≤ 4*k*∑ e ∈ G, (P e j).card := by
      calc
        _ = ∑ _ ∈ bad j, d^j.val := by rw [sum_const,smul_eq_mul]
        _ ≤ ∑ e ∈ bad j, 4*k*(P e j).card :=
          sum_le_sum fun _ m => (mem_filter.mp m).2.le
        _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _
                      (sum_le_sum_of_subset (filter_subset ..))
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hd j.val)
    nlinarith only [budget j,Nat.mul_le_mul_left (4*k) s]
  let D := univ.biUnion bad
  have small : 4*D.card ≤ G.card := by
    apply Nat.le_of_mul_le_mul_left _ hk
    have h := sum_le_sum (s := univ) (fun j _ => few j)
    rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
    rw [← mul_assoc,mul_comm k]
    exact (Nat.mul_le_mul_left _ card_biUnion_le).trans h
  refine ⟨G \ D,sdiff_subset,?_,?_⟩
  · have le : D ⊆ G := biUnion_subset.mpr fun _ _ => filter_subset ..
    rw [card_sdiff_of_subset le]
    omega
  intro e he j
  obtain ⟨m,no⟩ := mem_sdiff.mp he
  exact le_of_not_gt fun gt => no (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨m,gt⟩⟩)

/-- Exclude all charged contiguous segments, including segments crossing a
recursive branch boundary. P records parent supports indexed by peak edge. -/
def clearOf (π : B → V) (P : Sym2 B → Fin k → Finset (Finset V)) (p : List (Sym2 B)) :=
  ∀ u : List (Sym2 B), u <:+: p → ∀ e ∈ u, ∀ j, support π u ∉ P e j

variable [Fintype V] [Fintype B]
local notation "N" => Fintype.card V

theorem clearCount (c : Fin d) (hk : 0 < k) (hd : 4*f ≤ d)
    (h : CleanBounds G π F P f d) (hg : LoopFree G) (hw : Set.InjOn ρ ↑G)
    (buckets : 4*k*d*Fintype.card B ≤ G.card) (many : 4*N*d ≤ G.card)
    (record : GreedyRecord G π ρ F f k input W preH) :
    ∃ T : Finset (List (Sym2 B)), N*d^k ≤ T.card ∧
      ∀ p ∈ T, SALA G π ρ F k p ∧ clearOf π P p := by
  obtain ⟨Q,lower,inside⟩ := lemma_3_10 c hk hd h hg hw buckets many
  let A := univ.biUnion Q
  have good : ∀ p ∈ A, SALA G π ρ F k p ∧ clearOf π P p := by
    intro p hp
    obtain ⟨w,_,m⟩ := mem_biUnion.mp hp
    obtain ⟨_,_,e,x,t⟩ := inside w p m
    have inc := (alternating_info t).2.2.2.1
    have live := (mem_filter.mp (surviving_support inc)).2
    refine ⟨⟨⟨e,x,t.mono (filter_subset ..)⟩,surviving_simple record hw t,fun a ha =>
      disjoint_left.mpr (fun _ hv => clean_avoids (inc a ha) (live _ hv))⟩,?_⟩
    intro u sub a ha j charge
    have ui := fun z (hz : z ∈ u) => inc z (sub.subset hz)
    have ok := (mem_sdiff.mp (mem_filter.mp (ui a ha)).2).2
    exact ok (mem_union.mpr (.inr (mem_biUnion.mpr ⟨j,mem_univ _,
      mem_biUnion.mpr ⟨_,charge,surviving_support ui⟩⟩)))
  refine ⟨A,lower_from_expectation (Fintype.card_pos_iff.mpr ⟨fun _ : V => c⟩) ?_ lower,good⟩
  refine projection_mean c _ (support π) (fun p hp => (good p hp).1.2.1)
    Q id (fun _ _ _ _ _ eq => eq) ?_
  intro w p hp
  obtain ⟨_,_,_,_,t⟩ := inside w p hp
  exact ⟨mem_biUnion.mpr ⟨w,mem_univ _,hp⟩,surviving_support (alternating_info t).2.2.2.1⟩

/-- Deterministic reduction for all contiguous charges. The two substantive
inputs are aggregate rejection counts and capacity of uncharged paths. -/
theorem spannerSize (c : Fin d) (hk : 0 < k) (hd : 4*f ≤ d)
    (hg : LoopFree G) (hw : Set.InjOn ρ ↑G)
    (buckets : 32*k*d*Fintype.card B ≤ 2*G.card+32*k*d*N)
    (record : GreedyRecord G π ρ F f k input W preH)
    (two : ∀ e ∈ G, (parents π e).card = 2)
    (nodes : ∀ e ∈ G, ∀ j, ∀ S ∈ P e j, S.card = 2+j.val)
    (budget : ∀ j, 16*k^2*(∑ e ∈ G, (P e j).card) ≤ G.card*d^j.val)
    (quota : ∀ T : Finset (List (Sym2 B)),
      (∀ p ∈ T, SALA G π ρ F k p ∧ clearOf π P p) → T.card ≤ N*(N*q))
    (scale : N*q < d^k) : G.card ≤ 16*k*d*N := by
  by_contra! high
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
  have pos : 0 < N := by
    obtain ⟨e,_⟩ := card_pos.mp ((Nat.zero_le _).trans_lt high)
    exact Fintype.card_pos_iff.mpr ⟨leftEnd π e⟩
  apply (Nat.mul_lt_mul_of_pos_left scale pos).not_ge
  refine lo.trans (quota T ?_)
  intro p hp
  obtain ⟨⟨⟨e,x,a⟩,s,t⟩,cl⟩ := all p hp
  exact ⟨⟨⟨e,x,a.mono sub⟩,s,t⟩,cl⟩
end
end VFTEmulators.Record
