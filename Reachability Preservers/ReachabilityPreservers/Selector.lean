import ReachabilityPreservers.Greedy
namespace ReachabilityPreservers.Search
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V]

def tuning (n : ℕ) :=
  ((range (n+1)).filter (fun i => n^4 ≤ i^7)).min' (by
    refine ⟨n,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    cases n with
    | zero => decide
    | succ n => exact Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))

theorem tune {n : ℕ} (hn : 0 < n) :
    0 < tuning n ∧ n^4 ≤ tuning n ^ 7 ∧ tuning n ^ 7 ≤ 128*n^4 := by
  have u : tuning n ∈ (range (n+1)).filter (fun i => n^4 ≤ i^7) := min'_mem _ _
  obtain ⟨v,b⟩ := mem_filter.mp u
  have pos : 0 < tuning n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at b
    exact (show 0 < n^4 by positivity).not_ge b
  refine ⟨pos,b,?_⟩
  by_cases h : tuning n = 1
  · simp [h]; have t : 0 < n^4 := by positivity
    omega
  have lt : (tuning n-1)^7 < n^4 := by
    by_contra! a
    have q : tuning n ≤ tuning n-1 := min'_le ((range (n+1)).filter (fun i => n^4 ≤ i^7)) (tuning n-1) (mem_filter.mpr
      ⟨mem_range.mpr (by have := mem_range.mp v; omega),a⟩)
    omega
  calc
    _ ≤ (2*(tuning n-1))^7 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ lt.le

def order (V : Type*) [LinearOrder V] [Fintype V] :=
  let xs := (univ : Finset V).sort
  xs.flatMap fun s => xs.map fun t => (s,t)

omit [Nonempty V] in
theorem order_size : (order V).length = Fintype.card V ^ 2 := by
  simp [order,List.length_flatMap,sq]

def shrink (G P : Graph V) := reduce P (order V) G

omit [Nonempty V] in
theorem shrink_spec (G P : Graph V) (S : Finset V) (src : ∀ p ∈ P, p.1 ∈ S) :
    Preserves G (shrink G P) P ∧
    (shrink G P).card ≤ 3*Fintype.card V + Nat.sqrt (Fintype.card V * (P.card*S.card)) := by
  rw [shrink,reduce_eq]
  obtain ⟨h,w⟩ := prune_spec P (order V) G
  refine ⟨h,theorem_one_minimal (fun e he => w e ?_ he) src⟩
  exact List.mem_flatMap.mpr ⟨e.1,by simp,List.mem_map.mpr ⟨e.2,by simp,rfl⟩⟩

def route (G P : Graph V) (k r L : ℕ) :=
  let Q := P.filter fun p => p.1 ≠ p.2 ∧ k ≤ (middle G p).card
  let R := phases (middle G) r L Q
  rev (shrink (rev G) (R ×ˢ Q.image Prod.fst)) ∪ shrink G (R ×ˢ Q.image Prod.snd)

theorem route_spec (G P : Graph V) (k r L : ℕ) (hk : 0 < k)
    (hr : 2 * Fintype.card V ≤ (r+1) * k) (small : P.card < 2^L) :
    Preserves G (route G P k r L) (thick G P k) ∧ ∀ H, Preserves G H P →
      (route G P k r L).card ≤ 2 * (3 * Fintype.card V + Nat.sqrt (Fintype.card V * (r*L * H.card * (r*L)))) := by
  classical
  let Q := thick G P k
  have sub : Q ⊆ P := filter_subset _ _
  have fat (p) (hp : p ∈ Q) : k ≤ (via G p).card := (mem_filter.mp hp).2.2
  let R := phases (via G) r L Q
  obtain ⟨b,w⟩ := phases_spec (via G) k r L hk hr Q (lt_of_le_of_lt (card_le_card sub) small) fat
  let A := R ×ˢ Q.image Prod.fst
  let B := R ×ˢ Q.image Prod.snd
  let X := shrink (rev G) A
  let Y := shrink G B
  obtain ⟨x,bx⟩ := shrink_spec (rev G) A R fun _ h => (mem_product.mp h).1
  obtain ⟨y,by'⟩ := shrink_spec G B R fun _ h => (mem_product.mp h).1
  have eq : route G P k r L = rev X ∪ Y := by
    unfold route
    rw [middle_eq]
    have u : P.filter (fun p => p.1 ≠ p.2 ∧ k ≤ (via G p).card) = Q := by
      ext; simp [Q,thick]
    rw [u]
  rw [eq]
  refine ⟨⟨union_subset (rev_sub x.1) y.1,fun p hp _ => ?_⟩,fun H h => ?_⟩
  · obtain ⟨v,hv,t⟩ := w p hp
    obtain ⟨l,u⟩ := mem_via.mp t
    have a := x.2 (v,p.1) (mem_product.mpr ⟨hv,mem_image.mpr ⟨p,hp,rfl⟩⟩) (flipReach l)
    have d := y.2 (v,p.2) (mem_product.mpr ⟨hv,mem_image.mpr ⟨p,hp,rfl⟩⟩) u
    exact (liftReach subset_union_left (flipReach a)).trans (liftReach subset_union_right d)
  · have z := terminals h Q sub (fun p hp => ⟨(mem_filter.mp hp).2.1,through _ (hk.trans_le (fat p hp))⟩)
    have aux (T : Finset V) (ht : T.card ≤ H.card) :
        Nat.sqrt (Fintype.card V * ((R ×ˢ T).card * R.card)) ≤
        Nat.sqrt (Fintype.card V * (r*L * H.card * (r*L))) := by
      rw [card_product]
      exact Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul b ht) b))
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (bx.trans (Nat.add_le_add_left (aux _ z.1) _)))
      (by'.trans (Nat.add_le_add_left (aux _ z.2) _)))

end ReachabilityPreservers.Search
