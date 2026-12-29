import ShortcutComm.Refresh
import ShortcutComm.Extract
import ShortcutComm.PathBFS

/-! Algorithm 3. Each positive query returns a path in the original DAG.
Only its newly marked vertices, in order, enter the cover. -/

namespace ShortcutComm
open Protocol Labels

noncomputable section
variable {V : Type} {x : V} {xs p : List V} {G A B : Graph V} {D L : ℕ}

theorem Labels.Route.ordered (w : Route G x xs) : (x :: xs).Pairwise (Reach G) := by
  induction w with
  | stop => simp
  | step e rest ih =>
    rw [List.pairwise_cons]
    exact ⟨fun _ hm => (Reach.edge e).trans (rest.forward hm),ih⟩

theorem edges_of_ordered (h : p.Pairwise (Reach G)) : pathEdges p ≤ Reach G := by
  rintro u v ⟨a,b,ha⟩
  subst p
  have h' := (List.pairwise_append.mp h).2.1
  exact (List.pairwise_cons.mp h').1 v List.mem_cons_self

def Short (G : Graph V) (L : ℕ) : Prop :=
  ∀ x xs, Route G x xs → (x :: xs).length ≤ L

namespace Cover
variable [DecidableEq V] {M : Finset V} {Q : List (List V)} {t : Tables V}

def pathSet (Q : List (List V)) := Q.flatten.toFinset

@[simp] theorem mem_pathSet : x ∈ pathSet Q ↔ ∃ p ∈ Q, x ∈ p := by
  simp [pathSet,List.mem_flatten]

theorem pathSet_cons (p : List V) (Q : List (List V)) :
    pathSet (p :: Q) = p.toFinset ∪ pathSet Q := by simp [pathSet]

structure Segment (G : Graph V) (D : ℕ) (M : Finset V) (p : List V) : Prop where
  chain : p.Pairwise (Reach G)
  simple : p.Nodup
  large : D ≤ 2 * p.length
  disj : Disjoint M p.toFinset

structure Result (G : Graph V) (D : ℕ) (M : Finset V) (Q : List (List V)) : Prop where
  paths : ∀ p ∈ Q, Segment G D M p
  separate : Q.Pairwise (fun p q => Disjoint p.toFinset q.toFinset)
  covers : ∀ x xs, Route G x xs → 2 * (fresh (M ∪ pathSet Q) (x :: xs)).length < D

theorem Segment.size (h : Segment G D M p) : (M ∪ p.toFinset).card = M.card + p.length := by
  rw [Finset.card_union_of_disjoint h.disj,List.toFinset_card_of_nodup h.simple]

theorem Segment.extend (h : Segment G D M p) (q : Result G D (M ∪ p.toFinset) Q) :
    Result G D M (p :: Q) := by
  refine ⟨?_, List.pairwise_cons.mpr ⟨?_,q.separate⟩, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with e | ha
    · subst a; exact h
    · have hs := q.paths a ha
      exact {hs with disj := Disjoint.mono_left Finset.subset_union_left hs.disj}
  · intro a ha
    exact Disjoint.mono_left Finset.subset_union_right (q.paths a ha).disj
  · rw [pathSet_cons, ← Finset.union_assoc]
    exact q.covers

theorem segment_of_route (hg : DAG G) (p : Route G x xs)
    (hc : D ≤ 2 * (fresh M (x :: xs)).length) :
    Segment G D M (fresh M (x :: xs)) := by
  refine ⟨p.ordered.filter _, (p.simple hg).filter _, hc, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv hm
  have hf := (List.mem_filter.mp (List.mem_toFinset.mp hm)).2
  exact of_decide_eq_true hf hv

variable [Fintype V]

def Demand (D : ℕ) (t : Tables V) : Prop :=
  ∃ x, D ≤ 2 * combined t x ∧ ∀ y, combined t y ≤ combined t x

omit [DecidableEq V] in
theorem small_of_no_demand (h : ¬ Demand D t) (x : V) : 2 * combined t x < D := by
  by_contra hn
  obtain ⟨y, _, he⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset V)
    ⟨x,Finset.mem_univ _⟩ (combined t)
  have hb (z : V) : combined t z ≤ combined t y :=
    le_trans (Finset.le_sup (Finset.mem_univ z)) (le_of_eq he)
  exact h ⟨y,by have := hb x; omega,hb⟩

open Classical in
def collect (D : ℕ) :
    ℕ → Finset V → Tables V → Protocol (Graph V) (Graph V) (List (List V))
  | 0, _, _ => done []
  | fuel+1, M, t =>
    if h : Demand D t then
      (extract (combined t) h.choose).bind fun route =>
        let q := fresh M route
        let N := M ∪ q.toFinset
        (refresh N D t).bind fun z => (collect D fuel N z).map (List.cons q)
    else done []

def perPath (V : Type) [Fintype V] (L D : ℕ) := L * voteBits V + 2 * wordBits V D

structure Budget (D L : ℕ) (M : Finset V) (t : Tables V) (Q : List (List V)) (bits : ℕ) :
    Prop where
  count : Q.length * D + 2 * M.card ≤ 2 * Fintype.card V
  cost : bits ≤ Q.length * perPath V L D + 3 * weight t * wordBits V D

theorem collect_spec (hD : 1 ≤ D) (hg : DAG (A ⊔ B)) (hs : Short (A ⊔ B) L)
    (ht : Stable A B M D t) (fuel : ℕ) (hf : Fintype.card V < fuel + M.card) :
    Result (A ⊔ B) D M ((collect D fuel M t).out A B) ∧
    Budget D L M t ((collect D fuel M t).out A B) ((collect D fuel M t).cost A B) := by
  classical
  induction fuel generalizing M t with
  | zero =>
    have := M.card_le_univ
    omega
  | succ fuel ih =>
    rw [collect]
    split
    · rename_i h
      let r := h.choose
      let path := (extract (combined t) r).out A B
      let q := fresh M path
      let N := M ∪ q.toFinset
      let z := (refresh N D t).out A B
      let qs := (collect D fuel N z).out A B
      obtain ⟨xs,hxs,hp,cp⟩ := extract_spec hg ht.fixed r
      have hp' : Segment (A ⊔ B) D M q := by
        unfold q path
        rw [hxs]
        have hc := hp.count
        have hr : D ≤ 2 * combined t r := h.choose_spec.1
        exact segment_of_route hg hp.route (by omega)
      have bq := hp'.large
      have hN : N.card = M.card + q.length := hp'.size
      obtain ⟨hz,_,cz⟩ := mark_spec ht (show M ⊆ N from Finset.subset_union_left)
      obtain ⟨res, budget⟩ := ih hz (by omega)
      simp only [out_bind,cost_bind,out_map,cost_map]
      refine ⟨hp'.extend res,?_,?_⟩
      · change (q :: qs).length * D + 2 * M.card ≤ _
        rw [List.length_cons, Nat.succ_mul]
        have hb : qs.length * D + 2 * N.card ≤ _ := budget.count
        omega
      · change (extract (combined t) r).cost A B +
          ((refresh N D t).cost A B + (collect D fuel N z).cost A B) ≤
          (q :: qs).length * perPath V L D + 3 * weight t * wordBits V D
        have lp : (extract (combined t) r).cost A B ≤ L * voteBits V := by
          rw [cp,hxs]
          exact Nat.mul_le_mul_right _ (hs _ _ hp.route)
        have lq : (collect D fuel N z).cost A B ≤
            qs.length * perPath V L D + 3 * weight z * wordBits V D := budget.cost
        have lz : (refresh N D t).cost A B + 3 * weight z * wordBits V D ≤
            3 * weight t * wordBits V D + 2 * wordBits V D := by
          rw [← Nat.add_mul]; exact cz
        rw [List.length_cons, Nat.succ_mul]
        have hpw : perPath V L D = L * voteBits V + 2 * wordBits V D := rfl
        omega
    · rename_i h
      simp only [out_done, cost_done]
      refine ⟨⟨by simp, by simp, ?_⟩, ⟨?_,Nat.zero_le _⟩⟩
      · intro x xs p
        simp only [pathSet,List.flatten_nil,List.toFinset_nil,Finset.union_empty]
        exact no_path ht.fixed (small_of_no_demand h) p
      · simp only [List.length_nil,Nat.zero_mul,Nat.zero_add]
        exact Nat.mul_le_mul_left _ M.card_le_univ


def pathCover (V : Type) [Fintype V] [DecidableEq V] (D : ℕ) :=
  (Labels.init V D).bind (collect D (Fintype.card V + 1) ∅)

/-- Lemmas 10, 15, 16, and 23. L is the promised bound on path vertex count.
The last term accounts for path recovery and marking terminations. -/
theorem pathCover_spec (hD : 1 ≤ D) (hd : D ≤ Fintype.card V)
    (hg : DAG (A ⊔ B)) (hs : Short (A ⊔ B) L) :
    Result (A ⊔ B) D ∅ ((pathCover V D).out A B) ∧
    ((pathCover V D).out A B).length * D ≤ 2 * Fintype.card V ∧
    (pathCover V D).cost A B ≤
      (12 * (Fintype.card V * D) + 2 + 2 * Fintype.card V / D * (L + 2)) * voteBits V := by
  obtain ⟨hi,ci⟩ := init_spec A B hD
  obtain ⟨hr,hb⟩ := collect_spec hD hg hs hi (Fintype.card V + 1) (by omega)
  simp only [pathCover,out_bind,cost_bind]
  let t := (Labels.init V D).out A B
  let q := (collect D (Fintype.card V + 1) ∅ t).out A B
  have hq : q.length * D ≤ 2 * Fintype.card V :=
    le_trans (Nat.le_add_right _ _) hb.count
  refine ⟨hr,hq,?_⟩
  have hlen : q.length ≤ 2 * Fintype.card V / D := (Nat.le_div_iff_mul_le hD).mpr hq
  have hw : wordBits V D ≤ voteBits V := wordBits_le hd
  have hcost : q.length * perPath V L D ≤
      (2 * Fintype.card V / D * (L+2)) * voteBits V := by
    rw [Nat.mul_assoc, Nat.add_mul L]
    exact Nat.mul_le_mul hlen (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hw) _)
  have ht : weight t ≤ 2 * (Fintype.card V * D) := hi.weight_le
  have hwt : 3 * weight t * wordBits V D ≤ 6 * (Fintype.card V * D) * voteBits V :=
    Nat.mul_le_mul (by omega) hw
  have hci := le_trans ci (Nat.mul_le_mul_left _ hw)
  have htail := le_trans hb.cost (Nat.add_le_add hcost hwt)
  apply le_trans (Nat.add_le_add hci htail)
  rw [← Nat.add_mul _ _ (voteBits V), ← Nat.add_mul _ _ (voteBits V)]
  apply Nat.mul_le_mul_right
  omega

omit [Fintype V] in
/-- Coverage in Definition 6, in fact for all nonempty paths. -/
theorem Result.definition6 (h : Result G D ∅ Q) :
    (∀ p ∈ Q, p.Nodup ∧ pathEdges p ≤ Reach G ∧ D ≤ 2 * p.length) ∧
    Q.Pairwise (fun p q => Disjoint p.toFinset q.toFinset) ∧
    ∀ x xs, Route G x xs → 2 * (fresh (pathSet Q) (x :: xs)).length ≤ D := by
  refine ⟨?_,h.separate,?_⟩
  · intro p hp
    have hs := h.paths p hp
    exact ⟨hs.simple,edges_of_ordered hs.chain,hs.large⟩
  · intro x xs hw
    have hc := h.covers x xs hw
    rw [Finset.empty_union] at hc
    exact le_of_lt hc

end Cover
end
end ShortcutComm
