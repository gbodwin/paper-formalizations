import SparseV1.Zone
namespace SparseV1.Original
open Finset SlackSparsification
attribute [local instance] Classical.propDecidable

/-- After a block of ceil-scale length the fraction remaining halves. -/
theorem decay {n r : ℕ} (hr : 0 < r) (hle : r ≤ n) (k : ℕ) :
    2^k*(n-r)^((n/r+1)*k) ≤ n^((n/r+1)*k) := by
  have step (s : ℕ) : (n+s*r)*(n-r)^s ≤ n*n^s := by
    induction s with
    | zero => simp
    | succ s ih =>
      have h : (n+(s+1)*r)*(n-r) ≤ n*(n+s*r) := by
        have h1 : n-r+r=n := Nat.sub_add_cancel hle
        calc
          _ = (n+s*r)*(n-r) + (n-r)*r := by ring
          _ ≤ (n+s*r)*(n-r) + (n+s*r)*r :=
            Nat.add_le_add_left (Nat.mul_le_mul_right r (by omega)) _
          _ = _ := by rw [← mul_add,h1,mul_comm]
      rw [pow_succ,pow_succ,show (n+(s+1)*r)*((n-r)^s*(n-r)) =
        (n+(s+1)*r)*(n-r)*(n-r)^s by ring]
      exact (Nat.mul_le_mul_right _ h).trans (by
        rw [mul_assoc];exact (Nat.mul_le_mul_left n ih).trans_eq (by ring))
  have half : 2*(n-r)^(n/r+1) ≤ n^(n/r+1) := by
    apply Nat.le_of_mul_le_mul_left _ (hr.trans_le hle)
    have h : n < (n/r+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (by omega)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (show n*2 ≤ n+(n/r+1)*r by omega)).trans (step _)
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left half _

variable {V : Type*} [DecidableEq V] [Fintype V] {P : Family V} {r : ℕ}

def scan (n p : ℕ) := n*p+n+p

/-- One full incidence-matrix scan, n comparisons and p tests to delete
covered sets per actual selection. No charge for unused fuel. -/
inductive Greedy : Family V → ℕ → Finset V → Family V → ℕ → Prop
  | zero (P : Family V) : Greedy P 0 ∅ P 0
  | done (t : ℕ) : Greedy (∅ : Family V) t ∅ ∅ 0
  | step {P : Family V} {t : ℕ} {S : Finset V} {R : Family V} {c : ℕ} (v : V) (hp : P.Nonempty)
      (maximal : ∀ u : V, (hits P id u).card ≤ (hits P id v).card)
      (tail : Greedy (P \ hits P id v) t S R c) :
      Greedy P (t+1) (insert v S) R (scan (Fintype.card V) P.card+c)

theorem greedy_run (P : Family V) (hd : ∀ q ∈ P, 0 < q.card) (t : ℕ) :
    ∃ S R c, Greedy P t S R c := by
  induction t generalizing P with
  | zero => exact ⟨_,_,_,.zero P⟩
  | succ t ih =>
    by_cases hp : P.Nonempty
    · obtain ⟨q,hq⟩ := id hp
      have hn := (card_pos.mp (hd q hq)).mono (subset_univ q)
      obtain ⟨v,_,hv⟩ := exists_max_image univ (fun u => (hits P id u).card) hn
      obtain ⟨S,R,c,h⟩ := ih (P \ hits P id v) (fun q hq => hd q (mem_sdiff.mp hq).1)
      exact ⟨_,_,_,.step v hp (fun u => hv u (mem_univ _)) h⟩
    rw [not_nonempty_iff_eq_empty.mp hp]
    exact ⟨_,_,_,.done _⟩

theorem greedy_bound {S : Finset V} {R : Family V} {t c : ℕ}
    (h : Greedy P t S R c) (hd : ∀ q ∈ P, r ≤ q.card) :
    let n := Fintype.card V
    S.card ≤ t ∧ c ≤ t * scan n P.card ∧
    (∀ q ∈ P, q ∈ R ∨ ∃ v ∈ S, v ∈ q) ∧
    n^t*R.card ≤ (n-r)^t*P.card := by
  induction h with
  | zero P => simp
  | done t => simp
  | @step P t S R c v hp maximal tail ih =>
    obtain ⟨hs,hc,hcov,hdec⟩ := ih (fun q hq => hd q (mem_sdiff.mp hq).1)
    let n := Fintype.card V
    have count := card_sdiff_add_card_eq_card (hits_subset P id v)
    have le : scan n (P \ hits P id v).card ≤ scan n P.card := by
      unfold scan
      have hh := Nat.mul_le_mul_left n (show (P \ hits P id v).card ≤ P.card by omega)
      omega
    have pop : r * P.card ≤ n * (hits P id v).card := by
      calc
        _ = ∑ _ ∈ P, r := by simp [mul_comm]
        _ ≤ ∑ i ∈ P, i.card := sum_le_sum hd
        _ = ∑ u : V, (hits P id u).card := (sum_hits univ P id (fun _ _ => subset_univ _)).symm
        _ ≤ ∑ _ : V, (hits P id v).card := sum_le_sum (fun u _ => maximal u)
        _ = _ := by simp [n]
    have rem : n*(P \ hits P id v).card ≤ (n-r)*P.card := by
      rw [Nat.sub_mul]
      have := congrArg (n * ·) count
      rw [mul_add] at this
      omega
    refine ⟨(card_insert_le _ _).trans (by omega),?_,?_,?_⟩
    · rw [Nat.succ_mul,add_comm]
      exact Nat.add_le_add_right (hc.trans (Nat.mul_le_mul_left _ le)) _
    · intro q hq
      by_cases h : v ∈ q
      · exact Or.inr ⟨v,mem_insert_self _ _,h⟩
      rcases hcov q (mem_sdiff.mpr ⟨hq,fun hn => h (mem_filter.mp hn).2⟩) with hh|⟨u,hu,ht⟩
      · exact Or.inl hh
      exact Or.inr ⟨u,mem_insert_of_mem hu,ht⟩
    change n^(t+1)*R.card ≤ (n-r)^(t+1)*P.card
    rw [pow_succ,pow_succ,mul_comm (n^t),mul_assoc]
    apply (Nat.mul_le_mul_left _ hdec).trans
    rw [← mul_assoc,mul_comm n,mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left _ rem

theorem lemma_four (P : Family V) (hr : 0 < r) (hd : ∀ q ∈ P, r ≤ q.card)
    (k : ℕ) (hk : P.card < 2^k) :
    let n := Fintype.card V
    let t := (n/r+1)*k
    ∃ S c, Greedy P t S ∅ c ∧ S.card ≤ t ∧
      c ≤ (n+1)*k * scan n P.card ∧ ∀ q ∈ P, ∃ v ∈ S, v ∈ q := by
  intro n t
  by_cases hp : P.Nonempty
  · obtain ⟨q,hq⟩ := hp
    have hle := (hd q hq).trans (card_le_univ q)
    have hn : 0 < n := hr.trans_le hle
    obtain ⟨S,R,c,h⟩ := greedy_run P (fun q hq => hr.trans_le (hd q hq)) t
    obtain ⟨hs,hc,hcov,hdec⟩ := greedy_bound h hd
    have rem : R = ∅ := by
      have h1 : n^t * (2^k * R.card) ≤ n^t * P.card := by
        rw [mul_left_comm]
        apply (Nat.mul_le_mul_left _ hdec).trans
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (decay hr hle k)
      have h2 := Nat.le_of_mul_le_mul_left h1 (by positivity)
      by_contra hn'
      exact hk.not_ge ((Nat.le_mul_of_pos_right _ (card_pos.mpr
        (nonempty_iff_ne_empty.mpr hn'))).trans h2)
    subst R
    refine ⟨S,c,h,hs,hc.trans ?_,by simpa using hcov⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_le_self n r) 1))
  rw [not_nonempty_iff_eq_empty.mp hp]
  exact ⟨∅,0,.done t,by simp,by simp,by simp⟩

/-- Uniform sampling with replacement. Among all tuples, the probability
of missing some set is at most |P| / 2^k. -/
theorem sampling (P : Family V) (hr : 0 < r) (hd : ∀ q ∈ P, r ≤ q.card) (k : ℕ) :
    let n := Fintype.card V
    let t := (n/r+1)*k
    let bad := (univ : Finset (Fin t → V)).filter fun f => ∃ q ∈ P, ∀ i, f i ∉ q
    2^k * bad.card ≤ P.card * n^t := by
  intro n t bad
  let miss := fun q : Finset V => (univ : Finset (Fin t → V)).filter fun f => ∀ i, f i ∉ q
  have each (q) (hq : q ∈ P) : 2^k*(miss q).card ≤ n^t := by
    let A := (univ : Finset V) \ q
    let emb := fun f : ↥(miss q) => fun i : Fin t => (⟨f.val i,mem_sdiff.mpr
      ⟨mem_univ _,(mem_filter.mp f.property).2 i⟩⟩ : ↥A)
    have inj : Function.Injective emb := by
      intro f g eq
      exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun eq i))
    have h := Fintype.card_le_of_injective emb inj
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h
    have ha : A.card ≤ n-r := by
      have hc := card_sdiff_add_card_eq_card (subset_univ q)
      rw [card_univ] at hc
      have := hd q hq
      unfold A n;omega
    exact (Nat.mul_le_mul_left _ (h.trans (Nat.pow_le_pow_left ha _))).trans
      (decay hr ((hd _ hq).trans (card_le_univ _)) k)
  have sub : bad ⊆ P.biUnion miss := by
    intro f hf
    obtain ⟨q,hq,h⟩ := (mem_filter.mp hf).2
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [mul_sum]
  exact (sum_le_sum each).trans (by simp)
end SparseV1.Original
