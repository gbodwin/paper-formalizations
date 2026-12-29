import GreedyShortcuts.ChainCoverFlowPriceSweep

/-! A synchronous residual relaxation with walk witnesses. An improvement
after the vertex-count scan carries a walk that beats all shorter walks
with the same end and arbitrary starts. -/
namespace GreedyShortcuts.FlowPriceTransport.Sweep

open DirectedPaths SimpleGraph FiniteDifferenceConstraints
open LinearDistancePreservers.ConsistentTiebreaking

variable {n : ℕ}

/-- Keep the witness in reverse so a relaxation can prepend one dart. -/
structure ResidualWitness (n : ℕ) where
  start : Fin n
  finish : Fin n
  backwards : DWalk finish start
  price : ℤ

private def extendWitness (previous : ResidualWitness n) (a : Arc n) : Option (ResidualWitness n) :=
  if h : a.head ≠ previous.finish then
    some ⟨previous.start,a.head,.cons (by simpa using h) previous.backwards,previous.price+a.cost⟩
  else none

private def witnessRelax (old next : Vector (ResidualWitness n) n) (a : Arc n) :
    Vector (ResidualWitness n) n :=
  match extendWitness old[a.tail.val] a with
  | none => next
  | some p => if p.price < next[a.head.val].price then next.set a.head.val p else next

private def witnessPass (arcs : List (Arc n)) (old : Vector (ResidualWitness n) n) :
    Vector (ResidualWitness n) n := arcs.foldl (witnessRelax old) old

private def witnessScans (arcs : List (Arc n)) : ℕ → Vector (ResidualWitness n) n
  | 0 => Vector.ofFn fun v => ⟨v,v,.nil,0⟩
  | passes+1 => witnessPass arcs (witnessScans arcs passes)

variable (R : Fin n → Fin n → Prop) (cost : Fin n → Fin n → ℤ)

private def WitnessAt (rounds : ℕ) (v : Fin n) (p : ResidualWitness n) : Prop :=
  p.finish = v ∧ Allowed (Function.swap R) p.backwards ∧
    p.backwards.length ≤ rounds ∧ p.price = weight (Function.swap cost) p.backwards

private theorem witnessExtend_spec {p : ResidualWitness n} {a : Arc n} {rounds : ℕ}
    (hp : WitnessAt R cost rounds a.tail p) (ha : R a.tail a.head) (hc : a.cost = cost a.tail a.head)
    (hne : a.head ≠ a.tail) :
    ∃ q, extendWitness p a = some q ∧ WitnessAt R cost (rounds+1) a.head q ∧
      q.price = p.price + a.cost := by
  obtain ⟨hfinish,hpath,hlen,hprice⟩ := hp
  have hne' : a.head ≠ p.finish := fun h => hne (h.trans hfinish)
  let e : (⊤ : SimpleGraph (Fin n)).Adj a.head p.finish := by simpa using hne'
  refine ⟨⟨p.start,a.head,.cons e p.backwards,p.price+a.cost⟩,?_,⟨rfl,?_,?_,?_⟩,rfl⟩
  · simp [extendWitness,hne']
  · exact (allowed_cons _ e p.backwards).mpr ⟨by simpa [Function.swap,hfinish] using ha,hpath⟩
  · simpa only [Walk.length_cons] using Nat.succ_le_succ hlen
  · change p.price + a.cost = cost p.finish a.head + weight (Function.swap cost) p.backwards
    have hcost := hc.trans (congrArg (fun t => cost t a.head) hfinish.symm)
    rw [hprice,hcost,add_comm]

private theorem witnessRelax_spec {old next : Vector (ResidualWitness n) n} {rounds : ℕ}
    (hold : ∀ v : Fin n, WitnessAt R cost rounds v old[v.val])
    (hnext : ∀ v : Fin n, WitnessAt R cost (rounds+1) v next[v.val])
    {a : Arc n} (ha : R a.tail a.head) (hc : a.cost = cost a.tail a.head)
    (hne : a.head ≠ a.tail) :
    (∀ v : Fin n, WitnessAt R cost (rounds+1) v (witnessRelax old next a)[v.val]) ∧
    (∀ v : Fin n, (witnessRelax old next a)[v.val].price ≤ next[v.val].price) ∧
    (witnessRelax old next a)[a.head.val].price ≤ old[a.tail.val].price+a.cost := by
  obtain ⟨p,hp,hvalid,hprice⟩ := witnessExtend_spec R cost (hold a.tail) ha hc hne
  by_cases h : p.price < next[a.head.val].price
  · simp only [witnessRelax,hp,ite_eq_left h]
    refine ⟨?_,?_,?_⟩
    · intro v
      by_cases he : v = a.head
      · subst v
        simpa only [Vector.getElem_set_self] using hvalid
      · have hv : a.head.val ≠ v.val := fun hv => he (Fin.ext hv.symm)
        simpa only [Vector.getElem_set_ne _ _ hv] using hnext v
    · intro v
      by_cases he : v = a.head
      · subst v
        simpa only [Vector.getElem_set_self] using h.le
      · have hv : a.head.val ≠ v.val := fun hv => he (Fin.ext hv.symm)
        rw [Vector.getElem_set_ne _ _ hv]
    · simpa only [Vector.getElem_set_self] using hprice.le
  · simp only [witnessRelax,hp,ite_eq_right h]
    exact ⟨hnext,fun _ => le_rfl,(le_of_not_gt h).trans hprice.le⟩

private theorem witnessFold_spec {arcs : List (Arc n)} {old next : Vector (ResidualWitness n) n}
    {rounds : ℕ} (hrel : ∀ a ∈ arcs, R a.tail a.head ∧ a.cost = cost a.tail a.head)
    (hloop : ∀ v, ¬ R v v) (hold : ∀ v : Fin n, WitnessAt R cost rounds v old[v.val])
    (hnext : ∀ v : Fin n, WitnessAt R cost (rounds+1) v next[v.val]) :
    let out := arcs.foldl (witnessRelax old) next
    (∀ v : Fin n, WitnessAt R cost (rounds+1) v out[v.val]) ∧
    (∀ v : Fin n, out[v.val].price ≤ next[v.val].price) ∧
    ∀ a ∈ arcs, out[a.head.val].price ≤ old[a.tail.val].price+a.cost := by
  induction arcs generalizing next with
  | nil => exact ⟨hnext,fun _ => le_rfl,by simp⟩
  | cons a rest ih =>
    obtain ⟨ha,hc⟩ := hrel a List.mem_cons_self
    have hne : a.head ≠ a.tail := fun h => hloop a.tail (h ▸ ha)
    obtain ⟨hvalid,hmono,hbound⟩ := witnessRelax_spec R cost hold hnext ha hc hne
    obtain ⟨hvalid',hmono',hbound'⟩ := ih
      (fun b hb => hrel b (List.mem_cons_of_mem _ hb)) hvalid
    refine ⟨hvalid',fun v => (hmono' v).trans (hmono v),?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (hmono' b.head).trans hbound
    · exact hbound' b hb

private theorem witnessPass_spec {arcs : List (Arc n)} {old : Vector (ResidualWitness n) n}
    {rounds : ℕ} (hrel : ∀ a ∈ arcs, R a.tail a.head ∧ a.cost = cost a.tail a.head)
    (hloop : ∀ v, ¬ R v v) (hold : ∀ v : Fin n, WitnessAt R cost rounds v old[v.val]) :
    let out := witnessPass arcs old
    (∀ v : Fin n, WitnessAt R cost (rounds+1) v out[v.val]) ∧
    (∀ v : Fin n, out[v.val].price ≤ old[v.val].price) ∧
    ∀ a ∈ arcs, out[a.head.val].price ≤ old[a.tail.val].price+a.cost := by
  apply witnessFold_spec R cost hrel hloop hold
  intro v
  obtain ⟨hf,hw,hl,hp⟩ := hold v
  exact ⟨hf,hw,hl.trans (Nat.le_succ _),hp⟩

private theorem witnessScans_spec {arcs : List (Arc n)}
    (hrows : ∀ u v c, (⟨u,v,c⟩ : Arc n) ∈ arcs ↔ R u v ∧ c = cost u v)
    (hloop : ∀ v, ¬ R v v) (rounds : ℕ) :
    let out := witnessScans arcs rounds
    (∀ v : Fin n, WitnessAt R cost rounds v out[v.val]) ∧
    ∀ (v u : Fin n) (p : DWalk v u), Allowed (Function.swap R) p → p.length ≤ rounds →
      out[v.val].price ≤ weight (Function.swap cost) p := by
  induction rounds with
  | zero =>
    refine ⟨fun v => ?_,?_⟩
    · simp only [witnessScans,Vector.getElem_ofFn,Fin.eta]
      exact ⟨rfl,allowed_nil _ _,Nat.zero_le _,rfl⟩
    · intro v u p _ hl
      cases p with
      | nil => simp [witnessScans,weight]
      | cons _ _ => simp [Walk.length_cons] at hl
  | succ rounds ih =>
    have hrel (a : Arc n) (ha : a ∈ arcs) : R a.tail a.head ∧ a.cost = cost a.tail a.head :=
      (hrows _ _ _).mp (by cases a; exact ha)
    have hpass := witnessPass_spec R cost hrel hloop ih.1
    refine ⟨hpass.1,?_⟩
    intro v u p hp hl
    cases p with
    | nil =>
      exact (hpass.2.1 v).trans (ih.2 v v .nil (allowed_nil _ _) (Nat.zero_le _))
    | @cons v w u ed p =>
      obtain ⟨he,hp'⟩ := (allowed_cons _ ed p).mp hp
      have ha := (hrows w v (cost w v)).mpr ⟨he,rfl⟩
      have hh : (witnessPass arcs (witnessScans arcs rounds))[v.val].price ≤
          (witnessScans arcs rounds)[w.val].price+cost w v := hpass.2.2 _ ha
      have hl' : p.length ≤ rounds := by simpa only [Walk.length_cons,Nat.add_one_le_add_one_iff] using hl
      have hi := ih.2 w u p hp' hl'
      change (witnessPass arcs (witnessScans arcs rounds))[v.val].price ≤
        cost w v + weight (Function.swap cost) p
      omega

/-- Return feasible residual prices or a strictly improving walk witness. -/
def inspectResidual (arcs : List (Arc n)) : Vector ℤ n ⊕ ResidualWitness n :=
  let old := witnessScans arcs (n-1)
  let next := witnessPass arcs old
  match (List.finRange n).find? (fun v => next[v.val].price < old[v.val].price) with
  | none => .inl (old.map ResidualWitness.price)
  | some v => .inr next[v.val]

theorem inspectResidual_spec (arcs : List (Arc n))
    (hrows : ∀ u v c, (⟨u,v,c⟩ : Arc n) ∈ arcs ↔ R u v ∧ c = cost u v)
    (hloop : ∀ v, ¬ R v v) :
    match inspectResidual arcs with
    | .inl prices => ∀ u v, R u v → prices[v.val] ≤ prices[u.val]+cost u v
    | .inr p => Allowed (Function.swap R) p.backwards ∧
        p.backwards.length = n ∧ p.price = weight (Function.swap cost) p.backwards ∧
        ∀ u (q : DWalk p.finish u), Allowed (Function.swap R) q → q.length < n →
          p.price < weight (Function.swap cost) q := by
  let old := witnessScans arcs (n-1)
  let next := witnessPass arcs old
  have hrel (a : Arc n) (ha : a ∈ arcs) : R a.tail a.head ∧ a.cost = cost a.tail a.head :=
    (hrows _ _ _).mp (by cases a; exact ha)
  have hold := witnessScans_spec R cost hrows hloop (n-1)
  have hpass := witnessPass_spec R cost hrel hloop hold.1
  cases found : (List.finRange n).find? (fun v => next[v.val].price < old[v.val].price) with
  | none =>
    have no := found
    dsimp only [next,old] at no
    simp only [inspectResidual,no]
    intro u v huv
    simp only [Vector.getElem_map]
    have hnv : ¬ next[v.val].price < old[v.val].price := by
      have hnone := List.find?_eq_none.mp no
      simpa using hnone v (List.mem_finRange v)
    have hstep : next[v.val].price ≤ old[u.val].price+cost u v :=
      hpass.2.2 _ ((hrows u v _).mpr ⟨huv,rfl⟩)
    exact (le_of_not_gt hnv).trans hstep
  | some v =>
    have yes := found
    dsimp only [next,old] at yes
    simp only [inspectResidual,yes]
    have hlt : next[v.val].price < old[v.val].price := by
      simpa using List.find?_some found
    obtain ⟨hf,hp,hl,hc⟩ := hpass.1 v
    have hshort (a : Fin n) (h : a = v) (u : Fin n) (q : DWalk a u) (hq : Allowed (Function.swap R) q)
        (hl' : q.length < n) : next[v.val].price < weight (Function.swap cost) q := by
      subst a
      exact hlt.trans_le (hold.2 _ u q hq (by omega))
    have hnot : ¬ next[v.val].backwards.length < n := fun hs =>
      (not_lt_of_ge hc.ge) (hshort _ hf _ _ hp hs)
    have hbound : next[v.val].backwards.length ≤ n-1+1 := hl
    have hn : n-1+1 = n := by have := v.isLt; omega
    exact ⟨hp,Nat.le_antisymm (hbound.trans_eq hn) (Nat.le_of_not_gt hnot),hc,hshort _ hf⟩

end GreedyShortcuts.FlowPriceTransport.Sweep
