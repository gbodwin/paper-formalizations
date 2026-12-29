import ReachabilityPreservers.Transport

namespace ReachabilityPreservers.Rounding
open Finset Density
variable {V : Type*} [LinearOrder V] {G Q : Graph V} {d k : ℕ}

def link (G : Graph V) (s : V) : ℕ → V → Graph V
  | 0, _ => ∅
  | i+1, t =>
    let S := (layer G s i).filter fun u => (u,t) ∈ G
    if h : S.Nonempty then
      let u := S.min' h
      insert (u,t) (link G s i u)
    else link G s i t

theorem connect (G : Graph V) (s t : V) (d : ℕ) :
    link G s d t ⊆ G ∧ (link G s d t).card ≤ d ∧
    (t ∈ layer G s d → Reach (link G s d t) s t) := by
  induction d generalizing t with
  | zero =>
    refine ⟨empty_subset _,le_rfl,fun h => ?_⟩
    rw [mem_singleton.mp h]
  | succ i ih =>
    rw [link]
    dsimp only
    split
    next h =>
      let S := (layer G s i).filter fun u => (u,t) ∈ G
      let u := S.min' h
      have hu : u ∈ S := min'_mem _ _
      obtain ⟨a,b⟩ := mem_filter.mp hu
      obtain ⟨l,c,r⟩ := ih u
      exact ⟨insert_subset b l,(card_insert_le _ _).trans (Nat.succ_le_succ c),
        fun _ => (liftReach (subset_insert _ _) (r a)).tail (mem_insert_self _ _)⟩
    next h =>
      obtain ⟨l,c,r⟩ := ih t
      refine ⟨l,c.trans (Nat.le_succ _),fun m => r ?_⟩
      rcases mem_union.mp m with z|z
      · exact z
      obtain ⟨⟨u,v⟩,e,rfl⟩ := mem_image.mp z
      exact (h ⟨u,mem_filter.mpr (mem_filter.mp e).symm⟩).elim

def paths (G : Graph V) (d : ℕ) (R T : Finset V) :=
  (R ×ˢ T).biUnion fun p => link G p.1 d p.2

theorem paths_spec (G : Graph V) (d : ℕ) (R T : Finset V) :
    paths G d R T ⊆ G ∧ (paths G d R T).card ≤ R.card*T.card*d ∧
    ∀ s ∈ R, ∀ t ∈ T, t ∈ layer G s d → Reach (paths G d R T) s t := by
  refine ⟨biUnion_subset.mpr (fun p _ => (connect G p.1 p.2 d).1),?_,?_⟩
  · apply card_biUnion_le.trans
    simpa using sum_le_sum (s := R ×ˢ T) (fun p _ => (connect G p.1 p.2 d).2.1)
  · intro s a t b m
    exact liftReach (subset_biUnion_of_mem _ (mem_product.mpr ⟨a,b⟩ : (s,t) ∈ R ×ˢ T))
      ((connect G s t d).2.2 m)

def terminals (Q : Graph V) := max (Q.image Prod.fst).card (Q.image Prod.snd).card

variable [Fintype V] [Nonempty V] {x : LP V}

def large (x : LP V) (Q : Graph V) (d k : ℕ) :=
  (x.heavy Q).filter fun p => k ≤ (support x d p).card

def centers (x : LP V) (Q : Graph V) (d k : ℕ) :=
  let n := Fintype.card V
  Search.phases (support x d) (2*n/k) (2*bits n+1) (large x Q d k)

def backbone (G Q : Graph V) (x : LP V) (d k : ℕ) :=
  let R := centers x Q d k
  rev (paths (rev G) d (Q.image Prod.snd) R) ∪ paths G d (Q.image Prod.fst) R

theorem backbone_spec (ok : x.Feasible G Q d) (hk : 0 < k)
    (scale : Fintype.card V*d ≤ 2*k^2) :
    let Y := backbone G Q x d k
    Y ⊆ G ∧ (large x Q d k) ⊆ served Q Y ∧
    Y.card ≤ 24*bits (Fintype.card V)*k*terminals Q := by
  let n := Fintype.card V
  let R := centers x Q d k
  have valid : 2*n ≤ (2*n/k+1)*k := by rw [Nat.succ_mul _ k]; exact (Nat.lt_div_mul_add hk).le
  have small : (large x Q d k).card < 2^(2*bits n+1) := by
    apply lt_of_le_of_lt (Thin.cap _)
    rw [pow_succ 2 (2*bits n),mul_comm 2 (bits n),pow_mul]
    have u : n^2 ≤ (2^bits n)^2 := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le 2
    have gt : 0 < (2^bits n)^2 := by positivity
    exact lt_of_le_of_lt u (by omega)
  obtain ⟨bound,hit⟩ := Search.phases_spec (support x d) k _ _ hk valid _ small
    (fun p m => (mem_filter.mp m).2)
  obtain ⟨a,b,c⟩ := paths_spec (rev G) d (Q.image Prod.snd) R
  obtain ⟨l,u,w⟩ := paths_spec G d (Q.image Prod.fst) R
  refine ⟨union_subset (rev_sub a) l,?_,(card_union_le _ _).trans ?_⟩
  · intro p hp
    obtain ⟨v,hv,m⟩ := hit p hp
    have pq := (mem_filter.mp (mem_filter.mp hp).1).1
    obtain ⟨y,z⟩ := near (ok.flows p pq) m
    have left := w p.1 (mem_image.mpr ⟨p,pq,rfl⟩) v hv y
    have right := c p.2 (mem_image.mpr ⟨p,pq,rfl⟩) v hv z
    exact mem_filter.mpr ⟨pq,(Search.from_spec _ _ _).mpr
      ((liftReach subset_union_right left).trans (liftReach subset_union_left (flipReach right)))⟩
  · have q : 2*n/k*d ≤ 4*k := by
      apply Nat.le_of_mul_le_mul_right _ hk
      calc
        _ = 2*n/k*k*d := by ring
        _ ≤ 2*n*d := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ = 2*(n*d) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 2 scale
        _ = _ := by ring
    have bit : 1 ≤ bits n := Nat.succ_pos _
    have m : R.card*d ≤ 12*bits n*k := by
      calc
        _ ≤ (2*n/k*(2*bits n+1))*d := Nat.mul_le_mul_right _ bound
        _ = 2*n/k*d*(2*bits n+1) := by ring
        _ ≤ 4*k*(3*bits n) := Nat.mul_le_mul q (by omega)
        _ = _ := by ring
    have cost (T : Finset V) (ht : T.card ≤ terminals Q) :
        T.card*R.card*d ≤ 12*bits n*k*terminals Q := by
      rw [mul_comm T.card,mul_right_comm]; exact Nat.mul_le_mul m ht
    apply (Nat.add_le_add (card_image_le.trans (b.trans (cost _ (le_max_right _ _))))
      (u.trans (cost _ (le_max_left _ _)))).trans
    exact le_of_eq (by unfold n; ring)
end ReachabilityPreservers.Rounding
