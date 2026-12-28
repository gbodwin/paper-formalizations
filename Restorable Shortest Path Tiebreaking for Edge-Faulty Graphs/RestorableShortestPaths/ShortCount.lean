import RestorableShortestPaths.ShortExit

namespace RestorableShortestPaths.InternalFaults.Short
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Graph V}
  {S : Finset V} {ρ : Family V} {s t : V} {e f : Arc V} {L : Nat}
  {w : Arc V → Int}

omit [Fintype V] in
theorem small (gen : Generates G 1 w ρ) (S : Finset V) (t : V) (hl : 2 ≤ L) :
    ∃ A : Finset V, A.card ≤ S.card*(10*L^2) ∧ (∀ x ∈ A, G.adj x t) ∧
    ∀ s e f, Residual G ρ S t L s e f → ∀ p, Shortest (G.without [e,f]) s t p →
    p.length ≤ (ρ [] s t).length+2*(L*L)+2*L →
    ∃ q x, Shortest (G.without [e,f]) s t q ∧ Ends q x t ∧ x ∈ A := by
  have hπ : Tiebreaking G (ρ []) := gen.rpts [] (by simp [Valid]) (by simp)
  let b := 2*(L*L)+2*L
  have arith : 3*(b+1)+1 ≤ 10*L^2 := by
    unfold b
    have := Nat.mul_le_mul_right L hl
    rw [pow_two]
    omega
  have each (s : V) : ∃ A : Finset V, A.card ≤ 10*L^2 ∧ (∀ x ∈ A, G.adj x t) ∧
      ∀ e f, Residual G ρ S t L s e f → ∀ p, Shortest (G.without [e,f]) s t p →
        p.length ≤ (ρ [] s t).length+2*(L*L)+2*L →
        ∃ q x, Shortest (G.without [e,f]) s t q ∧ Ends q x t ∧ x ∈ A := by
    by_cases hj : Reach G s t
    · obtain ⟨A,ha,adj,good⟩ := Cutoff.bounded (hπ.hit hj) b
      refine ⟨A,ha.trans arith,adj,?_⟩
      intro e f res p hp len
      apply good e res.first f _ p hp
      · simpa only [b,Nat.add_assoc] using len
      · exact fun h => res.outside ⟨⟨_,res.source,h.1⟩,⟨_,res.source,h.2⟩⟩
    exact ⟨∅,by simp,by simp,fun _ _ res => (hj (active hπ res.first)).elim⟩
  choose A cert using each
  refine ⟨S.biUnion A,?_,?_,?_⟩
  · apply Finset.card_biUnion_le.trans
    simpa using (Finset.sum_le_sum (s:=S) (f:=fun s => (A s).card)
      (g:=fun _ => 10*L^2) (fun s _ => (cert s).1))
  · intro x hx
    obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp hx
    exact (cert s).2.1 x hs
  · intro s e f res p hp len
    obtain ⟨q,x,hq,he,hx⟩ := (cert s).2.2 e f res p hp len
    exact ⟨q,x,hq,he,Finset.mem_biUnion.mpr ⟨s,res.source,hx⟩⟩

theorem counts {n σ a b c : Nat} (hL : 0<L) (ha : a ≤ σ*(10*L^2))
    (hb : L*b ≤ σ*L*L+σ*L*L+n)
    (hc : L*c ≤ Counting.factor 1*(n+σ*L^(2^1))) :
    L*(a+b+c) ≤ 23*(n+σ*L^3) := by
  rw [show Counting.factor 1=9 by decide,show (2:Nat)^1=2 by decide] at hc
  have h₁ := Nat.mul_le_mul_left L ha
  rw [show L*(σ*(10*L^2)) = 10*(σ*L^3) by rw [pow_succ L 2]; ac_rfl] at h₁
  rw [Nat.mul_assoc σ,←pow_two] at hb
  have h₂ := Nat.mul_le_mul_left σ (Nat.pow_le_pow_right hL (by decide : 2≤3))
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem remaining (gen : Generates G 1 w ρ) (S : Finset V) (t : V) (hL : 0<L) :
    Remaining G ρ S t L := by
  classical
  by_cases hl : 2 ≤ L
  case neg =>
    let A := Finset.univ.filter (fun x => G.adj x t)
    have ha : A.card ≤ Fintype.card V := A.card_le_univ
    rw [show L=1 by omega]
    refine ⟨A,by rw [one_mul];omega,fun _ hx => (Finset.mem_filter.mp hx).2,?_⟩
    intro s e f _ hj ne
    obtain ⟨p,hp⟩ := hj.shortest
    obtain ⟨x,he⟩ := Cutoff.final_arc hp.walk (fun h => ne (Walk.nil_eq
      (h ▸ hp.walk : Walk (G.without [e,f]) s t [])))
    exact ⟨p,x,hp,he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,G.without_sub _ (hp.walk.mem_adj he.mem)⟩⟩
  let K := trimmed G (region ρ S t)
  obtain ⟨base,δ,_,_,all⟩ := theorem20 K finiteVertices
  obtain ⟨τ,hτ⟩ := (all 0).generate
  let g := perturbed base δ
  have hg : Generated K g (τ []) := hτ [] (by simp [Valid]) le_rfl
  obtain ⟨A,ha,adjA,good⟩ := small gen S t hl
  let B := Finset.univ.filter (fun z => G.adj z t ∧ Charged G ρ S t L g z)
  let C := preds G ρ 1 S t
  have hb : L*B.card ≤ S.card*L*L+S.card*L*L+Fintype.card V := by
    have nearL := Nat.mul_le_mul_right L (near_card (π:=ρ []) (S:=S) (t:=t) (L:=L))
    exact (charge_bound B (near (ρ []) S t L) (fiber K g t)
      (fun _ _ h => disjoint_fibers h) (fun _ h => (Finset.mem_filter.mp h).2.2)).trans
      (Nat.add_le_add_right (Nat.add_le_add nearL nearL) _)
  have hc := Counting.parametric gen.rpts gen.stable gen.consistent gen.setIndexed S t L hL
  refine ⟨(A ∪ B) ∪ C,?_,?_,?_⟩
  · exact (Nat.mul_le_mul_left L ((Finset.card_union_le ..).trans
      (Nat.add_le_add_right (Finset.card_union_le ..) _))).trans (counts hL ha hb hc)
  · intro z hz
    simp only [Finset.mem_union] at hz
    rcases hz with (h|h)|h
    · exact adjA _ h
    · exact (Finset.mem_filter.mp h).2.1
    · exact (mem_preds.mp h).adj gen.rpts
  intro s e f res hj ne
  have hπ : Tiebreaking G (ρ []) := gen.rpts [] (by simp [Valid]) (by simp)
  have hs : region ρ S t s :=
    .inl ⟨s,res.source,(hπ.hit (active hπ res.first)).walk.start_mem⟩
  obtain ⟨p,hp⟩ := hj.shortest
  obtain ⟨x,a,b,z,hx,wa,wb,opt,last,kind⟩ := leg hg (region_inside gen res) hs hp ne
  rcases charge_or_compare hL gen res hx wa wb opt last kind with charged|len|⟨r,y,hr,he,hy⟩
  · have hadj := G.without_sub _ (wb.mem_adj last.mem)
    exact ⟨_,z,opt,Cutoff.append_last _ last,Finset.mem_union.mpr (.inl
      (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hadj,charged⟩))))⟩
  · obtain ⟨r,y,hr,he,hy⟩ := good s e f res _ opt len
    exact ⟨r,y,hr,he,Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl hy)))⟩
  · exact ⟨r,y,hr,he,Finset.mem_union.mpr (.inr hy)⟩

end RestorableShortestPaths.InternalFaults.Short

namespace RestorableShortestPaths

/-- Theorem 25, upper bound. Distances include unreachable pairs,
with no ordering or orientation restriction on the list of faults. -/
theorem theorem25_upper {V : Type*} [Fintype V] [DecidableEq V] (G : Graph V) (S : Finset V) :
    ∃ H, Preserver G H S Finset.univ 2 ∧
      (edges H).card^3 ≤ 156^3 * Fintype.card V^5 * S.card := by
  exact InternalFaults.reduction G S (fun _ _ gen _ hL t =>
    InternalFaults.Short.remaining gen S t hL)

end RestorableShortestPaths
