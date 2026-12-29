import ReachabilityPreservers.Collisions

namespace ReachabilityPreservers
open Finset
section Greedy
variable {ι V : Type*} [DecidableEq V] [Fintype V]

def misses (T : ι → Finset V) (R : Finset V) (i : ι) := ∀ v ∈ R, v ∉ T i

open scoped Classical in
noncomputable def leftOver (T : ι → Finset V) (P : Finset ι) (R : Finset V) : Finset ι :=
  P.filter (misses T R)

theorem greedy (T : ι → Finset V) (P : Finset ι) (k : ℕ) :
    ∃ R : Finset V, R.card ≤ k ∧
      ∀ v : V, (k+1) * ((leftOver T P R).filter (fun i => v ∈ T i)).card ≤ P.card := by
  classical
  induction k generalizing P with
  | zero =>
    refine ⟨∅,by simp,fun v => ?_⟩
    rw [zero_add,one_mul]
    exact card_le_card ((filter_subset _ _).trans (filter_subset _ _))
  | succ k ih =>
    by_cases hv : (univ : Finset V).Nonempty
    · obtain ⟨w,_,hw⟩ := exists_max_image univ
        (fun v => (P.filter (fun i => v ∈ T i)).card) hv
      let Q := P.filter (fun i => w ∉ T i)
      obtain ⟨R,hR,hr⟩ := ih Q
      refine ⟨insert w R,(card_insert_le _ _).trans (Nat.succ_le_succ hR),fun v => ?_⟩
      have eq : leftOver T P (insert w R) = leftOver T Q R := by
        ext i
        simp [leftOver,misses,Q,and_assoc]
      rw [eq,add_mul,one_mul]
      have le : ((leftOver T Q R).filter (fun i => v ∈ T i)).card ≤
          (P.filter (fun i => w ∈ T i)).card := by
        apply le_trans _ (hw v (mem_univ _))
        exact card_le_card fun i hi => by
          obtain ⟨h1,h2⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h1).1).1,h2⟩
      apply (Nat.add_le_add (hr v) le).trans
      rw [add_comm]
      exact (card_filter_add_card_filter_not (s := P) (fun i => w ∈ T i)).le
    · exact ⟨∅,by simp,fun v => (hv ⟨v,mem_univ v⟩).elim⟩

theorem sum_incidence (T : ι → Finset V) (Q : Finset ι) :
    ∑ i ∈ Q, (T i).card = ∑ v : V, (Q.filter (fun i => v ∈ T i)).card := by
  simp only [card_filter]
  rw [sum_comm]
  simp

theorem hitting (T : ι → Finset V) (P : Finset ι) (k : ℕ) :
    ∃ R : Finset V, R.card ≤ k ∧
      (k+1) * (∑ i ∈ leftOver T P R, (T i).card) ≤ Fintype.card V * P.card := by
  obtain ⟨R,hR,h⟩ := greedy T P k
  refine ⟨R,hR,?_⟩
  rw [sum_incidence,mul_sum]
  simpa using sum_le_sum (s := univ) (fun v _ => h v)

end Greedy
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G P : Graph V}

open scoped Classical in
noncomputable def via (G : Graph V) (p : V × V) : Finset V :=
  univ.filter (fun v => Reach G p.1 v ∧ Reach G v p.2)

omit [DecidableEq V] in
theorem mem_via {p : V × V} {v : V} :
    v ∈ via G p ↔ Reach G p.1 v ∧ Reach G v p.2 := by simp [via]

theorem required_card (G : Graph V) (p : V × V) (A : Graph V)
    (h : ∀ e ∈ A, Requires G p e) : A.card ≤ (via G p).card := by
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro e he
    exact mem_via.mpr ⟨(h e he).enter.1,liftReach (erase_subset _ _) (h e he).parts.2.2⟩
  · exact fun _ he _ hf eq => enter_unique (h _ he).enter (h _ hf).enter eq

omit [Fintype V] in
theorem Requires.kept {p e : V × V} {H : Graph V} (h : Requires G p e) (sub : H ⊆ G)
    (r : Reach H p.1 p.2) : e ∈ H := by
  by_contra hn
  apply h.2
  exact liftReach (fun z hz => mem_erase.mpr ⟨fun eq => hn (eq ▸ hz),sub hz⟩) r

omit [Fintype V] in
theorem rev_sub {H : Graph V} (sub : H ⊆ rev G) : rev H ⊆ G := by
  intro e he
  exact mem_rev.mp (sub (mem_rev.mp he))

theorem connect (G P : Graph V) (R : Finset V)
    (h : ∀ p ∈ P, ∃ v ∈ R, v ∈ via G p) :
    ∃ H, H ⊆ G ∧ (∀ p ∈ P, Reach H p.1 p.2) ∧
      H.card ≤ 2 * (3 * Fintype.card V + Nat.sqrt (Fintype.card V * (P.card * R.card))) := by
  classical
  let w := fun p => if hp : p ∈ P then (h p hp).choose else p.1
  have wh (p) (hp : p ∈ P) : w p ∈ R ∧ w p ∈ via G p := by
    simp only [w,hp,↓reduceDIte]
    exact (h p hp).choose_spec
  let Q := fun f : V × V → V => P.image (fun p => (w p,f p))
  have src (f) : ∀ z ∈ Q f, z.1 ∈ R := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact (wh p hp).1
  obtain ⟨A,ha,ba⟩ := theorem_one (rev G) _ R (src Prod.fst)
  obtain ⟨B,hb,bb⟩ := theorem_one G _ R (src Prod.snd)
  refine ⟨rev A ∪ B,union_subset (rev_sub ha.1) hb.1,?_,?_⟩
  · intro p hp
    obtain ⟨l,r⟩ := mem_via.mp (wh p hp).2
    have pa := ha.2 (w p,p.1) (mem_image_of_mem _ hp) (flipReach l)
    have pb := hb.2 (w p,p.2) (mem_image_of_mem _ hp) r
    exact (liftReach subset_union_left (flipReach pa)).trans (liftReach subset_union_right pb)
  · rw [two_mul]
    have le (f) : Nat.sqrt (Fintype.card V * ((Q f).card * R.card)) ≤
        Nat.sqrt (Fintype.card V * (P.card * R.card)) :=
      Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ card_image_le))
    exact (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (ba.trans (Nat.add_le_add_left (le _) _)))
      (bb.trans (Nat.add_le_add_left (le _) _)))

theorem via_bound (h : Minimal G P) (R : Finset V) :
    G.card ≤ (∑ p ∈ leftOver (via G) P R, (via G p).card) +
      2 * (3 * Fintype.card V + Nat.sqrt (Fintype.card V * (P.card * R.card))) := by
  classical
  let M := leftOver (via G) P R
  let Q := P \ M
  obtain ⟨H,sub,hH,b⟩ := connect G Q R (by
    intro p hp
    obtain ⟨a,z⟩ := mem_sdiff.mp hp
    by_contra hn
    exact z (mem_filter.mpr ⟨a,fun v hv r => hn ⟨v,hv,r⟩⟩))
  let A := fun p => G.filter (Requires G p)
  have inc : G ⊆ M.biUnion A ∪ H := by
    intro e he
    obtain ⟨p,hp,r⟩ := h _ he
    by_cases hm : p ∈ M
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,hm,mem_filter.mpr ⟨he,r⟩⟩)
    · exact mem_union_right _ (r.kept sub (hH p (mem_sdiff.mpr ⟨hp,hm⟩)))
  apply ((card_le_card inc).trans (card_union_le _ _)).trans
  exact Nat.add_le_add (card_biUnion_le.trans
    (sum_le_sum fun p _ => required_card _ p _ fun _ he => (mem_filter.mp he).2))
    (b.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_le_card sdiff_subset)))) _)))

omit [DecidableEq V] [Fintype V] in
theorem cube_bracket (m : ℕ) : ∃ k : ℕ, k^3 ≤ m ∧ m < (k+1)^3 := by
  let Q := (range (m+1)).filter (fun k => k^3 ≤ m)
  have hz : 0 ∈ Q := by simp [Q]
  obtain ⟨k,hk,hm⟩ := exists_max_image Q id ⟨_,hz⟩
  refine ⟨k,(mem_filter.mp hk).2,?_⟩
  by_contra! hn
  have t : k+1 ≤ m := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hn
  exact (Nat.not_succ_le_self k) (hm (k+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩))

theorem theorem_two_minimal (h : Minimal G P) (k : ℕ)
    (hi : Fintype.card V * P.card < (k+1)^3) :
    G.card ≤ 6 * Fintype.card V + 3 * (k+1)^2 := by
  obtain ⟨R,hr,b⟩ := hitting (via G) P k
  have h1 : (∑ p ∈ leftOver (via G) P R, (via G p).card) ≤ (k+1)^2 :=
    Nat.le_of_mul_le_mul_left (b.trans (by nlinarith)) (by omega)
  have h2 : Nat.sqrt (Fintype.card V * (P.card * R.card)) ≤ (k+1)^2 := by
    have e := Nat.sqrt_le (Fintype.card V * (P.card * R.card))
    rw [← mul_assoc] at e
    have le := e.trans (Nat.mul_le_mul hi.le (hr.trans (Nat.le_succ k)))
    rw [mul_assoc (Fintype.card V)] at le
    nlinarith
  have z := via_bound h R
  omega

theorem theorem_two (G P : Graph V) :
    ∃ H, Preserves G H P ∧ ∃ k : ℕ, k^3 ≤ Fintype.card V * P.card ∧
      Fintype.card V * P.card < (k+1)^3 ∧
      H.card ≤ 6 * Fintype.card V + 3 * (k+1)^2 := by
  obtain ⟨H,sub,h⟩ := minimal_exists G P
  obtain ⟨k,l,u⟩ := cube_bracket (Fintype.card V * P.card)
  exact ⟨H,sub,k,l,u,theorem_two_minimal h k u⟩

end ReachabilityPreservers
