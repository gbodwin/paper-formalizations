import PathDiscrepancy.Subdivide

/-! Lemmas 6.5 and 6.10. One common shift on the expanded graph, then
suppress exactly the sites outside K. Filter by original sites after lifting. -/
namespace PathDiscrepancy.Grid
open Ordered Drawing Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {E : Finset Edge} {ψ : ℕ → R} {b W : R}
variable {O K : Finset (Site C)} {p : List (Site C)} {s t : Site C}

theorem expanded_unique (cols : integral O) (hs : s ∈ O)
    (src : route (sourceStep O E ψ b) s t p) (large : cost energy p < W) :
    ∃ r, uniqueSimple (expanded E ψ) (shifted W) s t r ∧
      cost (shifted W) r = cost (tariff W) p ∧ retain O r = p := by
  obtain ⟨r,hr,fr,cr⟩ := (source_refines E ψ b W cols (B := fun _ => True)
    (fun _ _ => trivial)).walk hs src
  obtain ⟨ar,nd⟩ := favored_route hr
  have riseP : route (fun u v => level u < level v) s t p :=
    ⟨src.1,src.2.1,src.2.2.imp (fun {_ _} h => source_rises h)⟩
  have riseR : route (fun u v => level u < level v) s t r :=
    ⟨hr.1,hr.2.1,hr.2.2.imp (fun {_ _} h => h.lt)⟩
  have eq : cost energy r = cost energy p := by
    have same := cr
    rw [rise_cost W riseR,rise_cost W riseP] at same
    exact add_right_cancel same
  have upR : up level r := hr.2.2.imp (fun {_ _} e => next_level e.segment)
  have closestR : r.IsChain (closest (strips C ψ E) b) :=
    hr.2.2.imp (fun {_ _} e => e.closest)
  exact ⟨r,drawing_unique (strips C ψ E) b ar nd upR closestR (eq.trans_lt large),
    (cost_shifted W ar.2.2).trans cr,fr⟩

theorem compressed_unique (cols : integral O) (sub : O ⊆ K) (hs : s ∈ O)
    (src : route (sourceStep O E ψ b) s t p) (pos : 0 < W) (large : cost energy p < W) :
    ∃ q, uniqueSimple (compressed E ψ K) (tariff W) s t q ∧ retain O q = p ∧
      q.toFinset ⊆ K ∧ q.IsChain (fun u v => level u < level v) := by
  obtain ⟨r,unique,cr,_⟩ := expanded_unique cols hs src large
  obtain ⟨q,hq,fq,cq⟩ := (source_refines E ψ b W cols (B := (· ∈ K))
    (fun _ h => sub h)).walk hs src
  obtain ⟨aq,nd⟩ := favored_route hq
  have positive : ∀ u v : Site C, expanded E ψ u v → 0 < shifted W u v :=
    fun u v _ => add_pos_of_nonneg_of_pos (energy_nn u v) pos
  obtain ⟨uq,keep⟩ := (suppression E ψ K W).transfer positive (sub hs) unique aq nd (cr.trans cq.symm)
  refine ⟨q,uq,fq,?_,hq.2.2.imp (fun {_ _} e => e.lt)⟩
  rw [← keep,retain_toFinset]
  exact inter_subset_left

theorem tariff_positive (E : Finset Edge) (ψ : ℕ → R) (K : Finset (Site C))
    (pos : 0 < W) : ∀ u v, compressed E ψ K u v → 0 < tariff W u v := by
  have step : ∀ u v, segment E ψ (· ∈ K) u v → 0 < tariff W u v := by
    rintro u v ⟨_,_,span,_⟩
    have lt : (level u:R) < level v := Nat.cast_lt.mpr (rank_strict u.1.property span.2.1)
    exact add_pos_of_nonneg_of_pos (energy_nn u v)
      (mul_pos (abs_pos.mpr (sub_pos.mpr lt).ne') pos)
  intro u v h
  rcases h with h|h
  · exact step _ _ h
  · rw [tariff_symm]
    exact step _ _ h

/-- The output vertex support is K, and rows use exactly their original
columns on O. No all-pairs or asymptotic assertion is made by this lemma. -/
theorem family {I : Type*} (P : Finset I) (paths : I → List (Site C))
    (cols : integral O) (sub : O ⊆ K)
    (given : ∀ i ∈ P, ∃ b s t, s ∈ O ∧ route (sourceStep O E ψ b) s t (paths i))
    {n B : ℕ} (hard : lowerWitness P O (fun i => (paths i).toFinset) n B) :
    ∃ (W : R) (Q : I → List (Site C)), 0 < W ∧
      (∀ u v, compressed E ψ K u v → 0 < tariff W u v) ∧
      (∀ i ∈ P, ∃ s t, uniqueSimple (compressed E ψ K) (tariff W) s t (Q i) ∧
        retain O (Q i) = paths i ∧ (Q i).toFinset ⊆ K ∧
        (Q i).IsChain (fun u v => level u < level v)) ∧
      lowerWitness P K (fun i => (Q i).toFinset) n B := by
  classical
  obtain ⟨W,pos,high⟩ := above_all P (fun i => cost energy (paths i))
  have each : ∀ i ∈ P, ∃ (q : List (Site C)) (s t : Site C),
      uniqueSimple (compressed E ψ K) (tariff W) s t q ∧ retain O q = paths i ∧
      q.toFinset ⊆ K ∧ q.IsChain (fun u v => level u < level v) := by
    intro i hi
    obtain ⟨b,s,t,hs,src⟩ := given _ hi
    obtain ⟨q,hq⟩ := compressed_unique cols sub hs src pos (high i hi)
    exact ⟨q,s,t,hq⟩
  choose! Q hQ using each
  refine ⟨W,Q,pos,tariff_positive _ _ _ pos,hQ,?_⟩
  apply hard.extend _ _ _ sub
  intro i hi
  obtain ⟨s,t,_,keep,_⟩ := hQ i hi
  refine ⟨i,hi,?_⟩
  rw [← keep,retain_toFinset,← inter_assoc,inter_self]

end PathDiscrepancy.Grid
