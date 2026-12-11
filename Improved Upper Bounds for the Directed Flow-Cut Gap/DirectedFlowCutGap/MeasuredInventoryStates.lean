import DirectedFlowCutGap.MeasuredInventoryCompression

/-! Use charged binary count-vector compression in each fixed-length
inventory round. Fees cover keys and reached comparisons between keys. -/
namespace DirectedFlowCutGap.MeasuredInventoryStates

open MeasuredInventoryCompression (compress compress_spec)
open UniformInventorySignatures (signature)

def extend {C : Type} (choices : List C) (tails : List (List C)) : List (List C) :=
  choices.flatMap fun cut => tails.map (List.cons cut)

def states {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C) :
    Nat → List (List C) × Nat
  | 0 => ([[]],0)
  | t+1 =>
    let prior := states present choices t
    let round := compress present (extend choices prior.1)
    (round.1,prior.2+round.2)

private theorem signature_cons {C : Type} {k : Nat} (present : C → Fin k → Bool) (cut : C)
    {L R : List C} (same : signature present L = signature present R) :
    signature present (cut::L) = signature present (cut::R) := by
  apply Vector.ext
  intro i fits
  have count := congrArg (fun v : Vector Nat k => v[i]) same
  simp only [signature,Vector.getElem_ofFn] at count ⊢
  simp only [List.countP_cons,count]

theorem states_spec {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C) (T : Nat) :
    let kept := (states present choices T).1
    (∀ L ∈ kept, L.length = T ∧ ∀ cut ∈ L, cut ∈ choices) ∧
      (∀ L : List C, L.length = T → (∀ cut ∈ L, cut ∈ choices) →
        ∃ R ∈ kept, signature present R = signature present L) ∧
      (kept.map (signature present)).Nodup := by
  induction T with
  | zero =>
    simp only [states,List.mem_singleton,List.length_eq_zero_iff,
      List.map_cons,List.map_nil,List.nodup_singleton,and_true]
    refine ⟨by simp, ?_⟩
    intro L empty _
    subst L
    exact ⟨[],rfl,rfl⟩
  | succ t ih =>
    let prior := (states present choices t).1
    let expanded := extend choices prior
    have extended (L : List C) (member : L ∈ expanded) :
        L.length = t+1 ∧ ∀ cut ∈ L, cut ∈ choices := by
      obtain ⟨cut,listed,mapped⟩ := List.mem_flatMap.mp member
      obtain ⟨rest,stored,rfl⟩ := List.mem_map.mp mapped
      obtain ⟨length,valid⟩ := ih.1 rest stored
      exact ⟨by simp [length],fun x member => (List.mem_cons.mp member).elim
        (fun same => same.symm ▸ listed) (valid x)⟩
    obtain ⟨sub,coverage,distinct,_⟩ := compress_spec present expanded
      (fun L member => (extended L member).1.le)
    refine ⟨fun L member => extended L (sub member),?_,distinct⟩
    intro L length chosen
    cases L with
    | nil => simp at length
    | cons cut rest =>
      have tailLength : rest.length = t := Nat.add_right_cancel length
      obtain ⟨R,kept,same⟩ := ih.2.1 rest tailLength (fun x listed => chosen x (List.mem_cons_of_mem _ listed))
      have member : cut::R ∈ expanded := List.mem_flatMap.mpr
        ⟨cut,chosen cut List.mem_cons_self,List.mem_map.mpr ⟨R,kept,rfl⟩⟩
      obtain ⟨S,stored,matchCount⟩ := coverage _ member
      exact ⟨S,stored,matchCount.trans (signature_cons present cut same)⟩

theorem states_length_le {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C) (T : Nat) :
    (states present choices T).1.length ≤ (T+1)^k := by
  classical
  let kept := (states present choices T).1
  let counts := (kept.map (signature present)).toFinset
  have fits (v : counts) (i : Fin k) : v.val[i.val] < T+1 := by
    obtain ⟨L,member,same⟩ := List.mem_map.mp (List.mem_toFinset.mp v.property)
    rw [← same]
    simp only [signature,Vector.getElem_ofFn]
    exact Nat.lt_succ_iff.mpr (List.countP_le_length.trans
      ((states_spec present choices T).1 L member).1.le)
  let embed (v : counts) (i : Fin k) : Fin (T+1) := ⟨v.val[i.val],fits v i⟩
  have injective : Function.Injective embed := by
    intro v u same
    apply Subtype.ext
    apply Vector.ext
    intro i bound
    exact congrArg Fin.val (congrFun same ⟨i,bound⟩)
  have bound := Fintype.card_le_of_injective embed injective
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe] at bound
  change (kept.map (signature present)).toFinset.card ≤ _ at bound
  rw [List.toFinset_card_of_nodup (states_spec present choices T).2.2,List.length_map] at bound
  exact bound

def roundBudget (k inventory T : Nat) : Nat :=
  inventory*(inventory*(k*(16*(T.size+1))+1)+1+k*MeasuredInventorySignature.countBudget T)

theorem states_steps_le {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C)
    (T : Nat) : (states present choices T).2 ≤ T*roundBudget k (choices.length*T^k) T := by
  have bounded (u : Nat) (fits : u ≤ T) :
      (states present choices u).2 ≤ u*roundBudget k (choices.length*T^k) T := by
    induction u with
    | zero => simp [states]
    | succ u ih =>
      let kept := (states present choices u).1
      let expanded := extend choices kept
      have length (L : List C) (member : L ∈ expanded) : L.length ≤ T := by
        obtain ⟨cut,_,inMap⟩ := List.mem_flatMap.mp member
        obtain ⟨rest,stored,rfl⟩ := List.mem_map.mp inMap
        simpa only [List.length_cons,((states_spec present choices u).1 rest stored).1] using fits
      have previous := ih ((Nat.le_succ u).trans fits)
      have charged := (compress_spec present expanded length).2.2.2
      have cap : expanded.length ≤ choices.length*T^k := by
        have statesBound := (states_length_le present choices u).trans (Nat.pow_le_pow_left fits k)
        have expandedLength : expanded.length = choices.length*kept.length := by
          simp [expanded,extend,List.length_flatMap]
        rw [expandedLength]
        exact Nat.mul_le_mul_left choices.length statesBound
      have round : (compress present expanded).2 ≤ roundBudget k (choices.length*T^k) T := by
        unfold roundBudget
        exact charged.trans (Nat.mul_le_mul cap (Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ cap) 1) _))
      change (states present choices u).2+(compress present expanded).2 ≤ _
      rw [Nat.succ_mul]
      omega
  exact bounded T le_rfl

def minimize {C B : Type} {k : Nat} [LE B] [DecidableLE B] (present : C → Fin k → Bool)
    (choices : List C) (T : Nat) (score : List C → B) : Option (List C) × Nat :=
  let rounds := states present choices T
  (rounds.1.minOn? score,rounds.2)

theorem minimize_spec {C B : Type} {k : Nat} [LinearOrder B] (present : C → Fin k → Bool)
    (choices : List C) {T : Nat} (score : List C → B)
    (sameScore : ∀ L R, L ∈ (states present choices T).1 → R.length = T → (∀ x ∈ R, x ∈ choices) →
      signature present L = signature present R → score L = score R)
    {R : List C} (length : R.length = T) (admitted : ∀ x ∈ R, x ∈ choices) :
    ∃ L, (minimize present choices T score).1 = some L ∧ L.length = T ∧ (∀ x ∈ L, x ∈ choices) ∧ score L ≤ score R := by
  obtain ⟨chosen,member,same⟩ := (states_spec present choices T).2.1 R length admitted
  obtain ⟨L,found⟩ := Option.isSome_iff_exists.mp (List.isSome_minOn?_of_mem (f := score) member)
  have valid := (states_spec present choices T).1 L (List.minOn?_mem found)
  have bounds : score L ≤ score chosen := by
    rw [← List.minOn_eq_of_minOn?_eq_some found]
    exact List.apply_minOn_le_of_mem member
  exact ⟨L,found,valid.1,valid.2,bounds.trans_eq (sameScore chosen R member length admitted same)⟩

end DirectedFlowCutGap.MeasuredInventoryStates
