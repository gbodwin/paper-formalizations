import VeryFaulty.Work
namespace VeryFaulty.Source
open BFS Finset
variable {V : Type} [Fintype V] [DecidableEq V] {R : Rel V}
  {sym : Bool} {s t : V} {S : Finset V} {f L k c : ℕ}

noncomputable def allArcs (R : Rel V) : Edges V :=
  univ.biUnion fun y => (preds R y).image (fun x => (x,y))

theorem all_card (R : Rel V) : (allArcs R).card ≤ arcsCount R :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

theorem all_mem (R : Rel V) (x y : V) : (x,y) ∈ allArcs R ↔ R x y := by
  constructor
  · intro h
    obtain ⟨v,_,he⟩ := mem_biUnion.mp h
    obtain ⟨u,hu,eq⟩ := mem_image.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact in_preds.mp hu
  exact fun h => mem_biUnion.mpr ⟨y,mem_univ _,mem_image.mpr ⟨x,in_preds.mpr h,rfl⟩⟩

theorem all_allowed (h : Valid sym R) : arcs sym (allArcs R) = R := by
  funext x y
  apply propext
  constructor
  · rintro (he|⟨hs,he⟩)
    · exact (all_mem R x y).mp he
    exact h hs ((all_mem R y x).mp he)
  exact fun he => .inl ((all_mem R x y).mpr he)

theorem trivial_source (h : Valid sym R) : Sourcewise R sym S f (allArcs R) := by
  unfold Sourcewise
  rw [all_allowed h]
  exact ⟨fun _ _ e => e,fun _ _ _ _ _ _ p => p.1⟩

theorem trivial_plus (h : Valid true R) : Additive R (allArcs R) f 2 := by
  unfold Additive
  rw [all_allowed h]
  exact ⟨fun _ _ e => e,fun _ _ _ _ d p => ⟨d,by omega,p⟩⟩

noncomputable def sourceResult (R : Rel V) (sym : Bool) (S : Finset V) (f L k : ℕ)
    (z : (tape V L k f).Ω) : Edges V × ℕ :=
  if S = ∅ then (∅,0)
  else if Fintype.card V ≤ 2*arcsCount R then (run R sym S f L k z,work R S f L k z)
  else (allArcs R,arcsCount R)

noncomputable def plusResult (R : Rel V) (f L k : ℕ)
    (z : Draw V (L^(2^f)) k × (tape V L k f).Ω) : Edges V × ℕ :=
  if Fintype.card V ≤ 2*arcsCount R then (runPlus R f L k z,
    work R (capped z.1) f L k z.2 + 2*arcsCount R + 4*Fintype.card V)
  else (allArcs R,arcsCount R)

theorem small_work {n m f : ℕ} (hn : 0 < n) (hf : 1 ≤ f) :
    m ≤ 34*f*n*m := Nat.le_mul_of_pos_left _ (by positivity)

theorem source_cost (R : Rel V) (sym : Bool) (S : Finset V) (hf : 1 ≤ f)
    (hn : 0 < Fintype.card V) (z : (tape V L k f).Ω) :
    (sourceResult R sym S f L k z).2 ≤ 34*f*Fintype.card V*arcsCount R := by
  unfold sourceResult
  split
  · exact Nat.zero_le _
  split
  · exact lemma22_scans _ _ _ _ _ _ hf hn (by assumption)
  exact small_work hn hf

theorem plus_cost (R : Rel V) (hf : 1 ≤ f) (hn : 0 < Fintype.card V)
    (z : Draw V (L^(2^f)) k × (tape V L k f).Ω) :
    (plusResult R f L k z).2 ≤ 44*f*Fintype.card V*arcsCount R := by
  unfold plusResult
  split
  next h =>
    have aux : arcsCount R ≤ f*Fintype.card V*arcsCount R :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have w := lemma22_scans R (capped z.1) f L k z.2 hf hn h
    simp only [Nat.mul_assoc] at w aux ⊢
    omega
  exact Nat.le_mul_of_pos_left _ (by positivity)

omit [DecidableEq V] in
theorem always {Ω : Type} [Fintype Ω] (hp : 0 < Fintype.card Ω) {P : Ω → Prop}
    (h : ∀ z, P z) (n c : ℕ) : WHP n c P :=
  ⟨∅,by simpa,fun z _ => h z⟩

theorem full21 (R : Rel V) (sym : Bool) (S : Finset V) (f c : ℕ) (valid : Valid sym R)
    (hn : 0 < Fintype.card V) (hf : 1 ≤ f) :
    ∃ L, 0 < L ∧
      (∀ z, (sourceResult R sym S f L (trials (Fintype.card V) f c) z).2 ≤
        34*f*Fintype.card V*arcsCount R) ∧
      WHP (Fintype.card V) c (fun z =>
      let k := trials (Fintype.card V) f c
      let H := (sourceResult R sym S f L k z).1
      Sourcewise R sym S f H ∧ H.card^(2^f) ≤
        S.card * (32*Fintype.card V*k)^(2^f) * Fintype.card V^(2^f-1)) := by
  by_cases hs : S = ∅
  · refine ⟨1,Nat.one_pos,source_cost R sym S hf hn,always (tape_pos hn) ?_ _ _⟩
    intro z
    subst S
    simp [sourceResult,Sourcewise,arcs,zero_pow (by positivity : 2^f ≠ 0)]
  have hS := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
  by_cases h : Fintype.card V ≤ 2*arcsCount R
  · obtain ⟨L,hl,ok⟩ := randomized21 R sym S f c valid hS
    refine ⟨L,hl,source_cost R sym S hf hn,?_⟩
    simpa only [sourceResult,ite_eq_right hs,ite_eq_left h] using ok
  refine ⟨1,Nat.one_pos,source_cost R sym S hf hn,always (tape_pos hn) ?_ _ _⟩
  intro z
  simp only [sourceResult,ite_eq_right hs,ite_eq_right h]
  have hk : 0 < trials (Fintype.card V) f c := lt_of_lt_of_le (Nat.succ_pos _) (trials_ge _ _ _)
  refine ⟨trivial_source valid,?_⟩
  apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn))
  apply le_trans _ (Nat.le_mul_of_pos_left _ hS)
  exact Nat.pow_le_pow_left ((all_card R).trans ((show arcsCount R ≤ Fintype.card V by omega).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans (Nat.le_mul_of_pos_right _ hk)))) _

theorem full28 (R : Rel V) (valid : Valid true R) (f c : ℕ)
    (hn : 0 < Fintype.card V) (hf : 1 ≤ f) :
    ∃ L, 0 < L ∧
      (∀ z, (plusResult R f L (trials (Fintype.card V) f c) z).2 ≤
        44*f*Fintype.card V*arcsCount R) ∧
      WHP (Fintype.card V) c (fun z =>
      let k := trials (Fintype.card V) f c
      let G := (plusResult R f L k z).1
      Additive R G f 2 ∧ G.card^(2^f+1) ≤
        (36*Fintype.card V*k)^(2^f+1) * Fintype.card V^(2^f)) := by
  by_cases h : Fintype.card V ≤ 2*arcsCount R
  · obtain ⟨L,hl,ok⟩ := randomized28 R valid f c hn
    refine ⟨L,hl,plus_cost R hf hn,?_⟩
    simpa only [plusResult,ite_eq_left h] using ok
  refine ⟨1,Nat.one_pos,plus_cost R hf hn,always ?_ ?_ _ _⟩
  · rw [Fintype.card_prod,Fintype.card_fun]
    exact Nat.mul_pos (Nat.pow_pos hn) (tape_pos hn)
  intro z
  simp only [plusResult,ite_eq_right h]
  have hk : 0 < trials (Fintype.card V) f c := lt_of_lt_of_le (Nat.succ_pos _) (trials_ge _ _ _)
  refine ⟨trivial_plus valid,?_⟩
  apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn))
  exact Nat.pow_le_pow_left ((all_card R).trans ((show arcsCount R ≤ Fintype.card V by omega).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 36)).trans (Nat.le_mul_of_pos_right _ hk)))) _
end VeryFaulty.Source
