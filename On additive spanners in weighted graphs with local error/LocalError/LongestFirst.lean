import LocalError.Deletion

noncomputable section
namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {N : Network V} {s t : V}
  {T H : Finset (Sym2 V)} {α W : ℝ}

abbrev hops (N : Network V) : Network V := ⟨N.G,fun _ => 1,fun _ => zero_lt_one⟩

omit [Fintype V] [DecidableEq V] in
theorem hopLength (p : N.G.Walk s t) : N.hops.cost p = p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [cost_cons,ih,Walk.length_cons,Nat.cast_succ,add_comm]

omit [Fintype V] [DecidableEq V] in
theorem hopCost (ht : N.UnitTree T) (p : N.G.Walk s t) (hp : Uses T p) :
    N.cost p ≤ N.hops.cost p := by
  induction p with
  | nil => simp
  | cons _ p ih =>
    rw [cost_cons,cost_cons]
    exact add_le_add (ht.2 _ (hp _ (by simp))) (ih (fun _ he => hp _ (by simp [he])))

omit [DecidableEq V] in
theorem hopRoute (ht : N.UnitTree T) {r : ℝ} (h : t ∈ N.hops.ball T s r) :
    N.Route T s t r := by
  obtain ⟨p,hp,hw⟩ := mem_ball.mp h
  exact ⟨p,hp,(hopCost ht p hp).trans hw⟩

def hopSet (N : Network V) (T : Finset (Sym2 V)) (α : ℝ)
    (u : Sym2 V → V) (e : Sym2 V) := N.hops.ball T (u e) (α*N.w e)

theorem Delete.disjoint {u : Sym2 V → V} {S J : Finset (Sym2 V)} {c : ℕ}
    (d : N.Delete u α S J c) (ht : N.UnitTree T) (ha : 0 ≤ α) :
    (J : Set (Sym2 V)).PairwiseDisjoint (N.hopSet T α u) := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact d.far ha i hi j hj hne
    (((hopRoute ht hv).trans (hopRoute ht hw).symm).mono (subset_univ _))

theorem longestFirst (ht : N.UnitTree T) (inc : T ⊆ H)
    (ha : 0 < α) (ha' : α ≤ 1) (hwT : W ≤ Fintype.card V)
    (p : N.G.Walk s t) (hs : N.Short p) (hw : ∀ e ∈ p.edges, N.w e ≤ W) :
    ∃ (u : Sym2 V → V) (x : Sym2 V → ℝ),
      (∀ e ∈ buy H p, N.Start p e (u e) (x e)) ∧
      (∃ J c, N.Delete u α (buy H p) J c) ∧
      ∀ J c, N.Delete u α (buy H p) J c →
        let X := J.biUnion (N.hopSet T α u)
        c ≤ (buy H p).card*((buy H p).card+1) ∧
        N.weight (buy H p) ≤ (1+4*α)*N.weight J ∧
        (J : Set (Sym2 V)).PairwiseDisjoint (N.hopSet T α u) ∧
        α*N.weight (buy H p)/10 ≤ (X.card:ℝ) ∧
        ∀ v ∈ X, N.Beside H p v (α*W) := by
  obtain ⟨u,x,hx,hsep⟩ := positions p
  have sub (e) (he : e ∈ buy H p) : e ∈ p.edges :=
    (List.mem_filter.mp (List.mem_toFinset.mp he)).1
  have hstart (e) (he : e ∈ buy H p) := (hx e (sub e he)).1
  refine ⟨u,x,hstart,N.deletion_exists u ha.le _,?_⟩
  intro J c d X
  have hdis := d.disjoint ht ha.le
  have hm := d.mass ha.le p hs x hstart (fun i hi j hj => hsep i (sub i hi) j (sub j hj))
  refine ⟨d.work ha.le,hm,hdis,?_,?_⟩
  · have count : α*N.weight J ≤ (X.card:ℝ) := by
      unfold X weight
      rw [card_biUnion hdis,Nat.cast_sum,mul_sum]
      refine sum_le_sum (fun e he => ?_)
      have hb := ((mul_le_of_le_one_left (N.pos e).le ha').trans (hw e (sub e (d.sub he)))).trans hwT
      exact ball_count (N := N.hops) (T := T) ⟨ht.1,fun _ _ => le_rfl⟩ (u e) hb
    have h5 : N.weight (buy H p) ≤ 5*N.weight J :=
      hm.trans (mul_le_mul_of_nonneg_right (by linarith) (N.weight_nn _))
    linarith [mul_le_mul_of_nonneg_left h5 ha.le,Nat.cast_nonneg (α := ℝ) X.card]
  · intro v hv
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
    obtain ⟨y,a,l,r,_,eq,_⟩ := hstart e (d.sub he)
    exact ⟨u e,l,.cons a r,eq,((hopRoute ht hv).mono inc).weaken
      (mul_le_mul_of_nonneg_left (hw e (sub e (d.sub he))) ha.le)⟩
end LocalError.Network
