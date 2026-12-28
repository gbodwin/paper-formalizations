import RestorableShortestPaths.DualOrder

/-! Disjoint cases for the two-fault sourcewise upper bound.
The remaining short-detour estimate is an explicit premise of the reduction. -/
namespace RestorableShortestPaths.InternalFaults
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Graph V}
  {S : Finset V} {ρ : Family V} {w : Arc V → Int} {t : V} {L : Nat}

structure Residual (G : Graph V) (ρ : Family V) (S : Finset V)
    (t : V) (L : Nat) (s : V) (e f : Arc V) : Prop where
  source : s ∈ S
  first : e ∈ ρ [] s t
  second : f ∈ ρ [e] s t
  expensive : ¬ cheap ρ S t L s e
  short : ¬ Long.LongTail G ρ S t s e L
  outside : ¬ (baseline (ρ []) S t f.1 ∧ baseline (ρ []) S t f.2)

def Remaining (G : Graph V) (ρ : Family V) (S : Finset V) (t : V) (L : Nat) :=
  ∃ A : Finset V, L*A.card ≤ 23*(Fintype.card V+S.card*L^3) ∧
    (∀ x ∈ A, G.adj x t) ∧ ∀ s e f, Residual G ρ S t L s e f → Serves G A s t [e,f]

theorem partition (gen : Generates G 1 w ρ) (hL : 0<L) (rem : Remaining G ρ S t L) :
    ∃ A : Finset V, L*A.card ≤ (30+Counting.factor 1)*(Fintype.card V+S.card*L^3) ∧
      (∀ x ∈ A, G.adj x t) ∧
      ∀ s ∈ S, ∀ F, Valid G F → F.length≤2 → Serves G A s t F := by
  have hπ : Tiebreaking G (ρ []) := gen.rpts [] (by simp [Valid]) (by simp)
  have hr : ∀ a ∈ S, ∀ b ∈ ρ [] a t, Generated (G.without [b]) w (ρ [b]) := by
    intro a _ b hb
    have hj : Reach G a t := by
      by_contra h
      simp [hπ.miss h] at hb
    exact gen [b] (Valid.cons (by simp [Valid]) ((hπ.hit hj).walk.mem_adj hb)) (by simp)
  obtain ⟨A,lA,gA,hA⟩ := pa_cover hπ (fun a ha b hb => (hr a ha b hb).scheme) hL
  obtain ⟨B,lB,gB,hB⟩ := Long.long_pairs hπ hr hL
  obtain ⟨C,lC,gC,hC⟩ := rem
  let D := preds G ρ 1 S t
  let U := (A ∪ B) ∪ (C ∪ D)
  have mem (x : V) : x ∈ U ↔ (x ∈ A ∨ x ∈ B) ∨ (x ∈ C ∨ x ∈ D) := by
    simp only [U,Finset.mem_union]
  refine ⟨U,?_,?_,?_⟩
  · have lD := Counting.parametric gen.rpts gen.stable gen.consistent gen.setIndexed S t L hL
    have hl := Nat.mul_le_mul_left S.card (Nat.pow_le_pow_right hL (by decide : 2≤3))
    have lp : L*D.card ≤ Counting.factor 1 * (Fintype.card V + S.card*L^3) :=
      lD.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hl _))
    have lu : U.card ≤ (A.card+B.card)+(C.card+D.card) :=
      (Finset.card_union_le ..).trans (Nat.add_le_add (Finset.card_union_le ..) (Finset.card_union_le ..))
    apply (Nat.mul_le_mul_left L lu).trans
    simp only [Nat.mul_add L,Nat.add_mul 30]
    rw [Nat.mul_assoc 2] at lB
    omega
  · intro x hx
    rcases (mem x).mp hx with (ha|hb)|(hc|hd)
    · exact gA x ha
    · exact gB x hb
    · exact gC x hc
    · exact (mem_preds.mp hd).adj gen.rpts
  · intro s hs F hv hf
    refine all_lists gen.rpts hs (fun x hx => (mem x).mpr (.inr (.inr hx))) ?_ hv hf
    intro e he f hm
    have useA (hi : inside (expanded ρ S t L) [e,f]) :=
      (hA s hs [e,f] hi).mono (B:=U) (fun x hx => (mem x).mpr (.inl (.inl hx)))
    by_cases cheapE : cheap ρ S t L s e
    · exact useA (inside_two hπ hs he (hr s hs e he).scheme cheapE hm)
    by_cases insideF : baseline (ρ []) S t f.1 ∧ baseline (ρ []) S t f.2
    · apply useA
      have h := inside_one hπ hs he _ List.mem_cons_self
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl
      · exact ⟨.inl h.1,.inl h.2⟩
      · exact ⟨.inl insideF.1,.inl insideF.2⟩
    by_cases long : Long.LongTail G ρ S t s e L
    · exact (hB s hs e he (fun h => cheapE (.inl h)) long f hm _ rfl).mono
        (fun x hx => (mem x).mpr (.inl (.inr hx)))
    exact (hC s e f ⟨hs,he,hm,cheapE,long,insideF⟩).mono
      (fun x hx => (mem x).mpr (.inr (.inl hx)))

theorem reduction (G : Graph V) (S : Finset V)
    (h : ∀ (w : Arc V → Int) ρ, Generates G 1 w ρ →
      ∀ L, 0<L → ∀ t, Remaining G ρ S t L) :
    ∃ H, Preserver G H S Finset.univ 2 ∧
      (edges H).card^3 ≤ (4*(30+Counting.factor 1))^3 * Fintype.card V^5 * S.card := by
  obtain ⟨_,_,_,_,all⟩ := theorem20 G finiteVertices
  obtain ⟨ρ,gen⟩ := (all 1).generate
  exact cube_bound (fun L hL t => partition gen hL (h _ ρ gen L hL t))

end RestorableShortestPaths.InternalFaults
