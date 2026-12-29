import ReachabilityPreservers.Supports
namespace ReachabilityPreservers.MDGC
open Finset FM
variable {V : Type*} [LinearOrder V] {u : Tree V} {Q : Graph V}

theorem fork_estimate (z : Prices V) (Q : Graph V) (a : Addr) (w : Weight V)
    (p : ℚ) (l r : Tree V) :
    let v := z.next a w
    estimate z Q a w p (.fork l r) = (∑ i ∈ items Q, (w i - v i))*p +
      estimate z Q (false::a) v p l + estimate z Q (true::a) v p r := by
  intro v
  rw [estimate,estimate,estimate,sum_mul,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have e (d : Bool) : descend (fun b => z.pass (b++a) i) d = fun b => z.pass (b++(d::a)) i := by
    funext b; simp [descend]
  simp only [support,e,List.nil_append,v,Prices.next]
  ring

theorem gate_estimate (z : Prices V) (Q : Graph V) (a : Addr) (w : Weight V)
    (p q : ℚ) (E : Graph V) (u : Tree V) :
    estimate z Q a w p (.gate E q u) = estimate z Q (false::a) w q u := by
  unfold estimate
  apply sum_congr rfl
  intro i _
  have e : descend (fun b => z.pass (b++a) i) false = fun b => z.pass (b++(false::a)) i := by
    funext b; simp [descend]
  rw [support,e]

/-- The recursive fee is attained for the affine upper support.
A gate chooses full or zero capacity according to the residual price. -/
theorem attain (z : Prices V) (Q : Graph V) (t : Tree V) (a : Addr) (w : Weight V)
    {p : ℚ} (hp : 0 ≤ p) :
    ∃ u, shape u = shape t ∧ nested p u ∧
      estimate z Q a w p u = bill u + z.fee Q w a t*p := by
  induction t generalizing a w p with
  | nil => exact ⟨.nil,rfl,trivial,by simp [estimate,support,bill,Prices.fee]⟩
  | leaf g =>
    refine ⟨.leaf g,rfl,trivial,?_⟩
    rw [estimate,bill,Prices.fee,sum_mul,zero_add]
    apply sum_congr rfl
    intro i _
    by_cases k : key i = g <;> simp [support,k]
  | gate E q t i =>
    let c := z.fee Q w (false::a) t
    by_cases b : (E.card:ℚ) ≤ c
    · obtain ⟨u,y,n,d⟩ := i (false::a) w hp
      refine ⟨.gate E p u,by rw [shape,shape,y],⟨hp,le_rfl,n⟩,?_⟩
      rw [gate_estimate]
      rw [d,bill,Prices.fee,max_eq_right (sub_nonneg.mpr b)]
      ring
    obtain ⟨u,y,n,d⟩ := i (false::a) w (le_refl 0)
    refine ⟨.gate E 0 u,by rw [shape,shape,y],⟨le_rfl,hp,n⟩,?_⟩
    rw [gate_estimate]
    rw [d,bill,Prices.fee,max_eq_left (sub_nonpos.mpr (le_of_not_ge b))]
    ring
  | fork l r i j =>
    obtain ⟨x,k,m,d⟩ := i (false::a) (z.next a w) hp
    obtain ⟨y,e,n,f⟩ := j (true::a) (z.next a w) hp
    refine ⟨.fork x y,by rw [shape,shape,k,e],⟨m,n⟩,?_⟩
    rw [fork_estimate,d,f,bill,Prices.fee]
    ring

theorem tree_complete (yes : ∃ t, Feasible u t Q) :
    ∃ t z, treeCheck u t Q z = true := by
  obtain ⟨p,h,v⟩ := domain u [] (const 1)
  obtain ⟨s,b,k⟩ := normalized_forms u Q
  have ok (x : Rates) : Sat s x ↔ 1 ≤ funds (fill x [] u) Q := by
    rw [b.sat]; constructor <;> intro e <;> linarith
  obtain ⟨t,e,m,n⟩ := yes
  obtain ⟨w,a⟩ := realized e
  have g : ∃ x, Sat p x ∧ Sat s x :=
    ⟨w,(v w).mpr (by rw [a];exact m),(ok w).mpr (by rw [a];exact n)⟩
  obtain ⟨x,j,f,px,sx,c,d⟩ := minimize h b.aff (bill_aff u []) g (fun y r => bill_nn ((v y).mp r))
  obtain ⟨z,eq,l⟩ := k _ _ c
  have fixed : shape u = u := by rw [← e];exact (full t).1
  have feasible : Feasible u (fill x [] u) Q :=
    ⟨(fill_shape _ _ _).trans fixed,(v x).mp px,(ok x).mp sx⟩
  have pos : 0 ≤ z.reward := eq.symm ▸ c.nn
  refine ⟨fill x [] u,z,?_⟩
  rw [treeCheck,Bool.and_eq_true,treePrimal_iff,decide_eq_true_eq]
  refine ⟨feasible,pos,le_antisymm ?_ (dual_bound pos feasible)⟩
  obtain ⟨y,r,ny,tight⟩ := attain z Q u [] z.initial zero_le_one
  obtain ⟨Y,uY⟩ := realized (r.trans fixed)
  have tY := d Y ((v Y).mpr (by rw [uY];exact ny))
  rw [l,uY,tight,mul_one] at tY
  rw [Prices.amount,eq]
  linarith

theorem tree_exists (t : Tree V) (Q : Graph V) :
    ∃ y z, treeAccept (shape t) y Q z = true := by
  by_cases h : ∃ y, Feasible (shape t) y Q
  · obtain ⟨y,z,u⟩ := tree_complete h
    exact ⟨y,z,by simp [treeAccept,u]⟩
  have b : funds (shape t) Q < 1 := lt_of_not_ge (fun l => h ((can_tree rfl).mpr l))
  refine ⟨shape t,⟨0,fun _ => 0,fun _ _ => 0⟩,?_⟩
  rw [treeAccept,Bool.or_eq_true]
  left;rw [Bool.and_eq_true];exact ⟨template_iff.mpr (full t),decide_eq_true b⟩
end ReachabilityPreservers.MDGC
