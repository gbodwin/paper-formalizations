import OnlineReachabilityPreservers.DenseScore
import OnlineReachabilityPreservers.LiftedBoxRows
import OnlineReachabilityPreservers.HalfThreeUpstreamMass

/-! Dense normalized maxima with unbounded original averages. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset

private theorem dense_selection (half : Bool) {k n p a b : ℕ}
    (ha : a ≤ n) (hb : b ≤ p) (pa : 0 < a) (pb : 0 < b)
    (seed : Fin b → List (Fin a)) (seedSimple : ∀ i, (seed i).Nodup)
    (ok : localOrderAdmissible half k seed) (rich : 8*(a+b) < ∑ i, (seed i).length) :
    ∃ v ≤ n, ∃ q ≤ p, 0 < v ∧ 0 < q ∧ ∃ paths : Fin q → List (Fin v),
      (∀ i, (paths i).Nodup) ∧ localOrderAdmissible half k paths ∧
      (∀ other : Fin q → List (Fin v), (∀ i, (other i).Nodup) →
        localOrderAdmissible half k other → (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      8*(v+q) < ∑ i, (paths i).length ∧ DenseScoreRecord half k v q (∑ i, (paths i).length) ∧
      (∑ i, (seed i).length)^10*(v*q)^3 ≤ (∑ i, (paths i).length)^10*(a*b)^3 := by
  have hn := pa.trans_le ha
  have hp := pb.trans_le hb
  classical
  have value (a b : ℕ) : ∃ M : ℕ, 0 < a → 0 < b → ∃ rows : Fin b → List (Fin a),
      (∀ i, (rows i).Nodup) ∧ localOrderAdmissible half k rows ∧
      (∀ other : Fin b → List (Fin a), (∀ i, (other i).Nodup) →
        localOrderAdmissible half k other → (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      a ≤ ∑ i, (rows i).length ∧ b ≤ ∑ i, (rows i).length ∧ (∑ i, (rows i).length) = M := by
    by_cases ok : 0 < a ∧ 0 < b
    · obtain ⟨rows,ss,legal,top,da,db⟩ := localOrderExtremal_isDense a b k half ok.1 ok.2
      exact ⟨_,fun _ _ => ⟨rows,ss,legal,top,da,db,rfl⟩⟩
    exact ⟨0,fun ha hb => (ok ⟨ha,hb⟩).elim⟩
  choose H spec using value
  let pool := (Icc 1 n) ×ˢ (Icc 1 p)
  have hit : (n,p) ∈ pool := mem_product.mpr ⟨mem_Icc.mpr ⟨hn,le_rfl⟩,mem_Icc.mpr ⟨hp,le_rfl⟩⟩
  let G (u t : ℕ) := if 8*(u+t) < H u t then H u t else 0
  let score (x : ℕ × ℕ) : ℚ := (G x.1 x.2:ℚ)^10 / ((x.1*x.2:ℕ):ℚ)^3
  obtain ⟨⟨v,q⟩,inPool,opt⟩ := exists_max_image pool score ⟨_,hit⟩
  obtain ⟨pv,hv⟩ := mem_Icc.mp (mem_product.mp inPool).1
  obtain ⟨pq,hq⟩ := mem_Icc.mp (mem_product.mp inPool).2
  obtain ⟨paths,ss,legal,top,dense,long,eq⟩ := spec v q pv pq
  have bound (a : ℕ) (ha : a ≤ n) (b : ℕ) (hb : b ≤ p) (pa : 0 < a) (pb : 0 < b)
      (rows : Fin b → List (Fin a)) (simple : ∀ i, (rows i).Nodup) (free : localOrderAdmissible half k rows) :
      8*(a+b) < ∑ i, (rows i).length →
      (∑ i, (rows i).length)^10*(v*q)^3 ≤ (G v q)^10*(a*b)^3 := by
    intro enough
    obtain ⟨other,_,_,high,_,_,total⟩ := spec a b pa pb
    have inside : (a,b) ∈ pool := mem_product.mpr ⟨mem_Icc.mpr ⟨pa,ha⟩,mem_Icc.mpr ⟨pb,hb⟩⟩
    have cmp := opt (a,b) inside
    dsimp only [score] at cmp
    have ratio := (div_le_div_iff₀ (by positivity) (by positivity)).mp cmp
    have h := (high rows simple free).trans_eq total
    have good : (∑ i, (rows i).length) ≤ G a b := by simpa [G,enough.trans_le h] using h
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left good _)).trans ?_
    exact_mod_cast ratio
  have first := bound a ha b hb pa pb seed seedSimple ok rich
  have positive : 8*(v+q) < H v q := by
    by_contra bad
    rw [show G v q = 0 by simp [G,bad],zero_pow (by decide : 10 ≠ 0),zero_mul] at first
    have mass : 0 < ∑ i, (seed i).length := by omega
    have : 0 < (∑ i, (seed i).length)^10*(v*q)^3 := by positivity
    omega
  have same : G v q = ∑ i, (paths i).length := by simp [G,positive,eq]
  rw [same] at first
  refine ⟨v,hv,q,hq,pv,pq,paths,ss,legal,top,positive.trans_eq eq.symm,?_,first⟩
  rw [← same]
  exact fun u hu t ht => bound u (hu.trans hv) t (ht.trans hq)

private theorem dense_scale {w n p H K : ℕ} (pw : 0 < w) (pn : 0 < n) (pp : 0 < p)
    (low : w^7 ≤ 8*K) (high : K^10*(n*p)^3 ≤ H^10*(w^6*w^6)^3)
    (cube : H^3 ≤ 1024*(n*p)^2) : w^68 ≤ 2^90*H^11 := by
  have raised : w^34*(n*p)^3 ≤ 8^10*H^10 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (w^6*w^6)^3 by positivity)
    calc
      _ = (w^7)^10*(n*p)^3 := by ring
      _ ≤ (8*K)^10*(n*p)^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left low _)
      _ = 8^10*(K^10*(n*p)^3) := by ring
      _ ≤ _ := by rw [mul_assoc (8^10)]; exact Nat.mul_le_mul_left _ high
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (n*p)^6 by positivity)
  calc
    _ = (w^34*(n*p)^3)^2 := by ring
    _ ≤ (8^10*H^10)^2 := Nat.pow_le_pow_left raised _
    _ = (8^20*H^11)*(H^3)^3 := by ring
    _ ≤ (8^20*H^11)*(1024*(n*p)^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cube _)
    _ = _ := by ring

/-- For each fixed exclusion rule and cutoff from three on, both
original averages can be arbitrarily large at exact budgets admitting
a distinct witness with all four original caps and retention 1/8. -/
theorem large_dense_score_frozen (half : Bool) {k r w : ℕ}
    (three : 3 ≤ k) (pr : 64 ≤ r) (pw' : 129 ≤ w) (big : 2^90*r^11 ≤ w^2) :
    ∃ n ≤ w^6, ∃ p ≤ w^6, 0 < n ∧ 0 < p ∧ ∃ paths : Fin p → List (Fin n),
      Function.Injective paths ∧ (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧
      localOrderAdmissible half k paths ∧
      (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) →
        localOrderAdmissible half k other → (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let H := ∑ i, (paths i).length
      r*w^6 ≤ H ∧ DenseScoreRecord half k n p H ∧
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
        localOrderAdmissible half k clean ∧ H ≤ 8*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ H ∧ frozenListCaps n p H clean := by
  have pw : 8 ≤ w := by omega
  have pos : 0 < w := by omega
  have scale : 0 < w^6 := by positivity
  have dense : 8*w^6 ≤ w^7 := by
    rw [show w^7 = w*w^6 by ring]
    exact Nat.mul_le_mul_right _ pw
  have bound : (w^7)^6 ≤ 512*(w^6*w^6)^3*max (w^6) (w^6) := by
    rw [max_self]
    calc
      _ = 1*(w^6*w^6)^3*w^6 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨a,ha,b,hb,rows,_,valid,free,low,_,_⟩ :=
    exists_frozen_full_all_of_symmetric_density scale scale dense dense bound
  have active : (pieceIncidences rows univ).Nonempty := by
    apply card_pos.mp
    rw [pieceIncidences_card (fun i => (valid i).2)]
    have : 0 < w^7 := by positivity
    omega
  obtain ⟨⟨i,x⟩,_⟩ := active
  have legal : localOrderAdmissible half k rows := by
    have full : BridgeFree (SourceAudit.BeforeIn rows) k := fun j _ => free j
    cases half
    · exact full
    · exact full.halfFree
  have rich : 8*(a+b) < ∑ i, (rows i).length := by
    have h := Nat.mul_le_mul_right (w^6) pw'
    rw [show w*w^6 = w^7 by ring] at h
    omega
  obtain ⟨n,hn,p,hp,pn,pp,paths,ss,ok,top,above,record,best⟩ :=
    dense_selection half ha hb (Nat.zero_lt_of_lt x.isLt) (Nat.zero_lt_of_lt i.isLt)
      rows (fun i => (valid i).2) legal rich
  have mode : HalfBridgeFree (SourceAudit.BeforeIn paths) k := by
    cases half
    · exact (show BridgeFree (SourceAudit.BeforeIn paths) k from ok).halfFree
    · exact ok
  have cube := (half_three_mass_cubic_or_linear paths ss mode three).resolve_left above.not_ge
  have bound' := dense_scale pos pn pp low (best.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul ha hb) 3))) cube
  let H := ∑ i, (paths i).length
  have mass : r*w^6 ≤ H := by
    apply (Nat.pow_le_pow_iff_left (by decide : 11 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^90 by positivity)
    calc
      _ = (2^90*r^11)*w^66 := by ring
      _ ≤ w^2*w^66 := Nat.mul_le_mul_right _ big
      _ = w^68 := by ring
      _ ≤ _ := bound'
  have large : 32*(n+p) ≤ H := by
    have := Nat.mul_le_mul_right (w^6) pr
    omega
  obtain ⟨dist,ne,v,hv,q,hq,out,injection,nonempty,simple,admissible,keep,under,caps⟩ :=
    dense_score_frozen (by omega) pn pp paths ss ok large record
  exact ⟨n,hn,p,hp,pn,pp,paths,dist,fun i => ⟨ne i,ss i⟩,ok,top,mass,record,v,hv,q,hq,out,
    injection,fun i => ⟨nonempty i,simple i⟩,admissible,keep,under,caps⟩

end OnlineReachabilityPreservers
