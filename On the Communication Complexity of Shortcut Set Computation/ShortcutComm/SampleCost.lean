import ShortcutComm.Overview
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Page 5, §2.1.2. The cost of searching in reverse from every
sampled path vertex. Averages are written as sums against the size
of the finite, nonempty uniform space. -/

namespace ShortcutComm.SampleCost
noncomputable section
open Sampling Chance Protocol Labels

section Counting
variable {α : Type} [DecidableEq α]

/-- Double-count weighted incidences. Every member of Q occurs in
the same number of size-k subsets, including at saturation. -/
theorem incidence (Q : Finset α) (k : ℕ) (w : α → ℕ) :
    Q.card * (∑ S ∈ Q.powersetCard k, ∑ x ∈ S, w x) =
      (Q.powersetCard k).card * k * (∑ x ∈ Q, w x) := by
  by_cases hk : k = 0
  · subst k; simp
  let b := (Q.card - 1).choose (k - 1)
  have count (x : α) (hx : x ∈ Q) :
      ((Q.powersetCard k).filter fun S => x ∈ S).card = b := by
    simpa [b] using Finset.card_filter_powersetCard_subset {x} Q k
      (Finset.singleton_subset_iff.mpr hx) (by simp; omega)
  have total (f : α → ℕ) : (∑ S ∈ Q.powersetCard k, ∑ x ∈ S, f x) =
      b * (∑ x ∈ Q, f x) := by
    calc
      _ = ∑ S ∈ Q.powersetCard k, ∑ x ∈ Q, if x ∈ S then f x else 0 := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [← Finset.sum_filter]
        have hs := (Finset.mem_powersetCard.mp hS).1
        have he : Q.filter (fun x => x ∈ S) = S := by
          ext x; simp only [Finset.mem_filter]; exact and_iff_right_of_imp (fun h => hs h)
        rw [he]
      _ = _ := by
        rw [Finset.sum_comm,Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← Finset.sum_filter,Finset.sum_const,count x hx,nsmul_eq_mul,Nat.cast_id]
  have eq : (Q.powersetCard k).card * k = b * Q.card := by
    have ho := total (fun _ => 1)
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at ho
    rw [← ho]
    calc
      _ = ∑ _S ∈ Q.powersetCard k, k := by simp
      _ = _ := Finset.sum_congr rfl fun S hS => (Finset.mem_powersetCard.mp hS).2.symm
  rw [total,eq]
  ring

end Counting

variable {n D L : ℕ} {G : Input n} {P : List (List (Fin n))}

abbrev Family (n : ℕ) := Finset (List (Fin n))
def roots (S : Family n) := S.biUnion List.toFinset
def Separate (Q : Family n) := (Q : Set (List (Fin n))).PairwiseDisjoint (fun p => p.toFinset)

theorem of_cover (hc : Cover.Result G D ∅ P) : Separate P.toFinset := by
  let R := fun a b : List (Fin n) => a ≠ b → Disjoint a.toFinset b.toFinset
  have hp : P.Pairwise R := by
    apply hc.separate.imp; intro a b h _; exact h
  have hq : P.Pairwise (flip R) := by
    apply hc.separate.imp; intro a b h _; exact h.symm
  intro a ha b hb
  exact List.Pairwise.forall_of_forall_of_flip (fun _ _ h => (h rfl).elim) hp hq
    (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)

theorem mean (Q : Family n) (sep : Separate Q) (k : ℕ) :
    Q.card * (∑ S ∈ Q.powersetCard k, (roots S).card) =
      (Q.powersetCard k).card * k * (roots Q).card := by
  have weight (S : Family n) (hs : S ⊆ Q) :
      (roots S).card = ∑ p ∈ S, p.toFinset.card :=
    Finset.card_biUnion (fun _ hx _ hy h => sep (hs hx) (hs hy) h)
  rw [weight Q (Finset.Subset.refl Q)]
  refine Eq.trans ?_ (incidence Q k (fun p => p.toFinset.card))
  exact congrArg (Q.card * ·) (Finset.sum_congr rfl fun S hS =>
    weight S (Finset.mem_powersetCard.mp hS).1)

/-- For any uniform fixed-size sample of rate at most m/D this needs
only vertex disjointness, with no bound on a single chain. -/
theorem rate {Q : Family n} (sep : Separate Q) {k m : ℕ}
    (hk : k ≤ Q.card) (hr : k * D ≤ m * Q.card) :
    (∑ S ∈ Q.powersetCard k, (roots S).card) * D ≤
      (Q.powersetCard k).card * (m * n) := by
  by_cases h : Q.card = 0
  · have : k = 0 := by omega
    simp [this,roots]
  have hu : (roots Q).card ≤ n := by simpa using (roots Q).card_le_univ
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h)
  rw [← Nat.mul_assoc,mean Q sep]
  calc
    _ = (Q.powersetCard k).card * ((k*D) * (roots Q).card) := by ring
    _ ≤ (Q.powersetCard k).card * ((m*Q.card) * n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hr hu)
    _ = _ := by ring

/-- Expand a chain in the transitive closure to an original route. -/
theorem chain_route {x : Fin n} {xs : List (Fin n)}
    (h : (x :: xs).Pairwise (Reach G)) :
    ∃ ys, Route G x ys ∧ ∀ z ∈ x :: xs, z ∈ x :: ys := by
  induction xs generalizing x with
  | nil => exact ⟨[],.stop _,fun _ hz => hz⟩
  | cons y xs ih =>
    obtain ⟨hxy,ht⟩ := List.pairwise_cons.mp h
    obtain ⟨ys,w,hw⟩ := ih ht
    obtain ⟨_,walk⟩ := hxy y List.mem_cons_self
    obtain ⟨zs,v,hv⟩ := walk.before w
    refine ⟨zs,v,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hm
    · exact List.mem_cons_self
    · exact hv _ (hw _ hm)

theorem volume (hc : Cover.Result G D ∅ P) (hs : Short G L) :
    (roots P.toFinset).card ≤ P.toFinset.card * L := by
  refine le_trans Finset.card_biUnion_le ?_
  have each : ∀ p ∈ P.toFinset, p.toFinset.card ≤ L := by
    intro p hp
    cases p with
    | nil => simp
    | cons x xs =>
      obtain ⟨ys,w,hw⟩ := chain_route (hc.paths _ (List.mem_toFinset.mp hp)).chain
      have sub : (x :: xs).toFinset ⊆ (x :: ys).toFinset :=
        fun _ h => List.mem_toFinset.mpr (hw _ (List.mem_toFinset.mp h))
      exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans (hs _ _ w))
  exact (Finset.sum_le_sum each).trans (le_of_eq (by simp))

/-- Algorithm 1 rounds up. The extra term costs at most one path's
length by the bounded-path promise in §4, even for a tiny cover. -/
theorem rounded (hc : Cover.Result G D ∅ P) (hs : Short G L)
    (hl : L * D ≤ 2*n) (hd : 1 ≤ D) (h : ℕ) :
    (∑ S ∈ samples P.toFinset D h, (roots S).card) * D ≤
      (samples P.toFinset D h).card * ((32*h+2) * n) := by
  let Q := P.toFinset
  let k := size Q.card D h
  let z := (Q.powersetCard k).card
  by_cases he : Q.card = 0
  · have hk : k = 0 := Nat.eq_zero_of_le_zero ((size_le _ _ _).trans he.le)
    change (∑ S ∈ Q.powersetCard k, (roots S).card) * D ≤ _
    simp [hk,roots]
  have hu : (roots Q).card ≤ n := by simpa using (roots Q).card_le_univ
  have hv : (roots Q).card ≤ Q.card * L := volume hc hs
  have ha : k * D * (roots Q).card ≤ Q.card * ((32*h+2)*n) := by
    calc
      _ ≤ (32*h*Q.card+D) * (roots Q).card := Nat.mul_le_mul_right _ (size_mul _ _ hd)
      _ = 32*h*Q.card*(roots Q).card + D * (roots Q).card := by ring
      _ ≤ 32*h*Q.card*n + D * (Q.card * L) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hv)
      _ = 32*h*Q.card*n + Q.card * (L*D) := by ring
      _ ≤ 32*h*Q.card*n + Q.card * (2*n) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero he)
  change Q.card * ((∑ S ∈ Q.powersetCard k, (roots S).card) * D) ≤ Q.card * (z * _)
  rw [← Nat.mul_assoc,mean Q (of_cover hc)]
  calc
    _ = z * (k * D * (roots Q).card) := by unfold z; ring
    _ ≤ z * (Q.card * ((32*h+2)*n)) := Nat.mul_le_mul_left _ ha
    _ = _ := by ring

/-- Reverse BFS answers every source query for each sampled destination.
A common leaf records just the relation needed by the two players. -/
def search : List (Fin n) → Protocol (Input n) (Input n) (Input n)
  | [] => .done ⊥
  | y :: ys => (BFS.bfsIn y).bind fun t =>
      (search ys).map fun T => fun u v => (v = y ∧ u ∈ t.vs) ∨ T u v

def price (n : ℕ) := 8 * n * Upper.width n

theorem incoming (A B : Input n) (y : Fin n) :
    (BFS.bfsIn y).cost A B ≤ price n := by
  have hu := (BFS.bfsIn_spec A B y).2.2.2
  have hsize : ((BFS.bfsIn y).out A B).vs.card ≤ n := by
    simpa using ((BFS.bfsIn y).out A B).vs.card_le_univ
  have hw := Protocol.edge_width (Fin n)
  rw [Fintype.card_fin] at hw
  unfold BFS.roundBits at hu
  refine hu.trans ((Nat.mul_le_mul hsize
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hw))).trans ?_)
  exact le_of_eq (by unfold price Upper.width; ring)

theorem search_spec (A B : Input n) (ys : List (Fin n)) :
    (∀ u v, (search ys).out A B u v ↔ v ∈ ys ∧ Reach (A ⊔ B) u v) ∧
      (search ys).cost A B ≤ ys.length * price n := by
  induction ys with
  | nil => exact ⟨fun _ _ => by simp [search],Nat.zero_le _⟩
  | cons y ys ih =>
    simp only [search,out_bind,out_map,cost_bind,cost_map,List.length_cons,Nat.succ_mul]
    constructor
    · intro u v
      rw [(BFS.bfsIn_spec A B y).2.1,ih.1,List.mem_cons]
      by_cases he : v = y
      · subst v; simp
      · simp [he]
    · rw [Nat.add_comm]
      exact Nat.add_le_add ih.2 (incoming A B y)

def table (G : Input n) (S : Family n) : Input n :=
  fun u v => v ∈ roots S ∧ Reach G u v

def reverseBFS (S : Family n) := search (roots S).toList

theorem reverse_spec (A B : Input n) (S : Family n) :
    (reverseBFS S).out A B = table (A ⊔ B) S ∧
    (reverseBFS S).cost A B ≤ (roots S).card * price n := by
  obtain ⟨h,b⟩ := search_spec A B (roots S).toList
  refine ⟨?_,by simpa only [reverseBFS,Finset.length_toList] using b⟩
  funext u v
  exact propext (by simpa only [reverseBFS,table,Finset.mem_toList] using h u v)

/-- The test depends only on the common sample. Aborting sends zero bits. -/
def capped (limit : ℕ) (S : Family n) :
    Protocol (Input n) (Input n) (Option (Input n)) :=
  if (roots S).card ≤ limit then (reverseBFS S).map some else .done none

theorem capped_spec (A B : Input n) (limit : ℕ) (S : Family n) :
    (capped limit S).cost A B ≤ limit * price n ∧
    ((capped limit S).out A B = some (table (A ⊔ B) S) ↔ (roots S).card ≤ limit) ∧
    (limit < (roots S).card →
      (capped limit S).out A B = none ∧ (capped limit S).cost A B = 0) := by
  obtain ⟨hout,hcost⟩ := reverse_spec A B S
  by_cases h : (roots S).card ≤ limit
  · unfold capped
    simp only [h,↓reduceIte,cost_map,out_map,hout]
    exact ⟨hcost.trans (Nat.mul_le_mul_right _ h),by simp,
      fun a => (Nat.not_lt.mpr h a).elim⟩
  · simp [capped,h]

/-- Finite Markov bound applied to a nonnegative count. No independence
between the individual paths is needed. -/
theorem abort_count (U : Finset (Family n)) {M : ℕ} (hm : 0 < M)
    (hmean : (∑ S ∈ U, (roots S).card) ≤ U.card * M) (r : ℕ) :
    Bound U (fun S => (roots S).card ≤ r*M) 1 r := by
  let F := bad U (fun S => (roots S).card ≤ r*M)
  have hs : F ⊆ U := fun _ h => (mem_bad.mp h).1
  have hb : (∑ _S ∈ F, r*M) ≤ ∑ S ∈ F, (roots S).card := by
    refine Finset.sum_le_sum fun S hS => ?_
    exact le_of_lt (Nat.lt_of_not_ge (mem_bad.mp hS).2)
  have he := hb.trans ((Finset.sum_le_sum_of_subset hs).trans hmean)
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,← Nat.mul_assoc,mul_comm F.card] at he
  rw [Bound,one_mul]
  exact Nat.le_of_mul_le_mul_right he hm

theorem charges (A B : Input n) (U : Finset (Family n)) {M : ℕ} (hm : 0 < M)
    (hmean : (∑ S ∈ U, (roots S).card) ≤ U.card * M) (r : ℕ) :
    (∑ S ∈ U, (reverseBFS S).cost A B) ≤ U.card * (M * price n) ∧
    (∀ S, (capped (r*M) S).cost A B ≤ r*M * price n) ∧
    Bound U (fun S => (capped (r*M) S).out A B = some (table (A ⊔ B) S)) 1 r := by
  refine ⟨?_,fun S => (capped_spec A B (r*M) S).1,?_⟩
  · apply (Finset.sum_le_sum (fun S _ => (reverse_spec A B S).2)).trans
    rw [← Finset.sum_mul,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hmean
  · exact (abort_count U hm hmean r).mono fun S _ h => (capped_spec A B (r*M) S).2.1.mpr h

/-- Page 5 with n = D³. At h logarithmic, the bounds are respectively
O(D² log n) vertices and O(D⁵ log² n) expected bits. The public cap
multiplies the bit budget by r and adds at most 1/r failure. -/
theorem page_five {A B : Input (D^3)} {Q : List (List (Fin (D^3)))}
    (hd : 1 ≤ D) (hc : Cover.Result (A ⊔ B) D ∅ Q)
    (hs : Short (A ⊔ B) L) (hl : L * D ≤ 2 * D^3) (h r : ℕ) :
    let U := samples Q.toFinset D h
    let M := (32*h+2) * D^2
    let C := 8 * (32*h+2) * Upper.width (D^3) * D^5
    U.Nonempty ∧
    (∑ S ∈ U, (roots S).card) ≤ U.card * M ∧
    (∑ S ∈ U, (reverseBFS S).cost A B) ≤ U.card * C ∧
    (∀ S, (capped (r*M) S).cost A B ≤ r*C) ∧
    Bound U (fun S => (capped (r*M) S).out A B = some (table (A ⊔ B) S)) 1 r := by
  intro U M C
  have hm : 0 < M := Nat.mul_pos (by omega) (Nat.pow_pos hd)
  have he : (∑ S ∈ U, (roots S).card) ≤ U.card * M := by
    apply Nat.le_of_mul_le_mul_right _ hd
    exact (rounded hc hs hl hd h).trans (le_of_eq (by unfold M U; ring))
  have hcst : M * price (D^3) = C := by unfold M price C; ring
  obtain ⟨ex,worst,good⟩ := charges A B U hm he r
  rw [hcst] at ex
  exact ⟨samples_nonempty _ _ _,he,ex,fun S =>
    (worst S).trans (le_of_eq (by rw [Nat.mul_assoc,hcst])),good⟩

/-- The independent vertex draw does not change the abort probability.
A quarter-error budget is available with a fourfold public cap. -/
theorem joint {A B : Input (D^3)} {Q : List (List (Fin (D^3)))}
    (hd : 1 ≤ D) (hc : Cover.Result (A ⊔ B) D ∅ Q)
    (hs : Short (A ⊔ B) L) (hl : L * D ≤ 2 * D^3) (h : ℕ) :
    Bound (Algorithm.space D h Q) (fun ω =>
      (capped (4*((32*h+2)*D^2)) ω.2).out A B = some (table (A ⊔ B) ω.2)) 1 4 :=
  (page_five hd hc hs hl h 4).2.2.2.2.right _

/-- The same bit and error conclusions for any disjoint family when
the sampling fraction itself is at most m/D. -/
theorem uniform {Q : Family (D^3)} (sep : Separate Q) {k m : ℕ}
    (hd : 1 ≤ D) (hm : 0 < m) (hk : k ≤ Q.card) (hr : k*D ≤ m*Q.card)
    (A B : Input (D^3)) (r : ℕ) :
    let U := Q.powersetCard k
    let M := m * D^2
    U.Nonempty ∧ (∑ S ∈ U, (roots S).card) ≤ U.card * M ∧
    (∑ S ∈ U, (reverseBFS S).cost A B) ≤ U.card * (M * price (D^3)) ∧
    (∀ S, (capped (r*M) S).cost A B ≤ r*M * price (D^3)) ∧
    Bound U (fun S => (capped (r*M) S).out A B = some (table (A ⊔ B) S)) 1 r := by
  intro U M
  have hp : U.Nonempty := by
    rw [← Finset.card_pos,Finset.card_powersetCard]
    exact Nat.choose_pos hk
  have he : (∑ S ∈ U, (roots S).card) ≤ U.card * M := by
    apply Nat.le_of_mul_le_mul_right _ hd
    exact (rate sep hk hr).trans (le_of_eq (by unfold U M; ring))
  exact ⟨hp,he,charges A B U (Nat.mul_pos hm (Nat.pow_pos hd)) he r⟩

/-- Include any other success event on the same two draws, with no
independence assumption about that event. -/
theorem bounded_error {A B : Input (D^3)} {Q : List (List (Fin (D^3)))}
    (hd : 1 ≤ D) (hc : Cover.Result (A ⊔ B) D ∅ Q)
    (hs : Short (A ⊔ B) L) (hl : L * D ≤ 2 * D^3) (h : ℕ)
    {F : Algorithm.Coins (Fin (D^3)) → Prop}
    (hf : Bound (Algorithm.space D h Q) F 1 12) :
    Bound (Algorithm.space D h Q) (fun ω =>
      F ω ∧ (capped (4*((32*h+2)*D^2)) ω.2).out A B = some (table (A ⊔ B) ω.2)) 1 3 := by
  have hq := joint hd hc hs hl h
  unfold Bound at hq
  have he := hf.and (b := 3) (q := fun ω =>
      (capped (4*((32*h+2)*D^2)) ω.2).out A B = some (table (A ⊔ B) ω.2))
      (by unfold Bound; omega)
  unfold Bound at he ⊢
  omega

/-- Instantiate the hypotheses on the cover actually chosen after the
paper's longest-path reduction. n is still the original public size. -/
theorem chosen {A B : Input (D^3)} (hg : DAG (A ⊔ B)) (hd : 1 ≤ D) (h : ℕ) :
    let V := Fin (D^3)
    let s := ((Dags.prepare V D).out A B).1
    let a := Bypass.residual s A
    let b := Bypass.residual s B
    let Q := (Cover.pathCover V D).out a b
    let U := samples Q.toFinset D h
    let M := (32*h+2) * D^2
    let C := 8 * (32*h+2) * Upper.width (D^3) * D^5
    U.Nonempty ∧ (∑ S ∈ U, (roots S).card) ≤ U.card * M ∧
    (∑ S ∈ U, (reverseBFS S).cost a b) ≤ U.card * C ∧
    (∀ S, (capped (4*M) S).cost a b ≤ 4*C) ∧
    Bound U (fun S => (capped (4*M) S).out a b = some (table (a ⊔ b) S)) 1 4 := by
  intro V s a b Q U M C
  have hn : D ≤ Fintype.card (Fin (D^3)) := by
    rw [Fintype.card_fin]
    exact Nat.le_self_pow (by decide) _
  obtain ⟨hi,hs,_⟩ := Dags.prepare_spec hg hd hn
  have he : a ⊔ b = Bypass.residual s (A ⊔ B) := Bypass.residual_sup _ _ _
  have hg' : DAG (a ⊔ b) := he.symm ▸ hi.dag hg
  have hs' : Short (a ⊔ b) (ceilDiv (Fintype.card (Fin (D^3))) D) := he.symm ▸ hs
  have hl := (Bypass.ceil_bounds hd hn).2.2
  have hq := (Cover.pathCover_spec hd hn hg' hs').1
  rw [Fintype.card_fin] at hl hs'
  exact page_five hd hq hs' hl h 4

end
end ShortcutComm.SampleCost
