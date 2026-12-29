import WeightedAdditive.Rounds
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

def Round (G : Graph V) (P : Finset (V × V)) (budget : ℕ) (err : ℝ) :=
  ∃ H ⊆ G.E, #H ≤ budget ∧ ∃ T : Finset (V × V), 128*#T ≤ #P ∧
    ∀ p ∈ P, p ∉ T → OK G H err p

variable [Fintype V] {P : Finset (V × V)} {q : ℕ}
local notation "n" => Fintype.card V

omit [Fintype V] in
theorem scale {q k d m : ℕ} (h : q ≠ 0) (eq : q = k*d) : m ≤ k*((m/q+1)*d) := by
  exact (Nat.lt_mul_div_succ m (Nat.pos_of_ne_zero h)).le.trans
    (by rw [eq]; apply le_of_eq; ring)

omit [Fintype V] in
theorem price {q d m p : ℕ} (hp : p ≤ d*q) : p * (m/q) ≤ m*d := by
  calc
    _ ≤ d*q * (m/q) := Nat.mul_le_mul_right _ hp
    _ = q*(m/q)*d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le ..)

theorem roundTwo (G : Graph V) (hn : 0 < n) (hq : 0 < q) (hp : #P ≤ q^3) :
    Round G P (1538*n*q) (2*G.W) := by
  obtain ⟨F,hl,sf⟩ := init G q
  have s := scale (m := n) (q := q^2) (k := q) (d := q) (by positivity) (by ring)
  obtain ⟨A,sa,ca,T,ct,hit⟩ := longPhase hl P hn hq s
  obtain ⟨B,sb,cb,buy⟩ := constrained G F P (n/q^2)
  have b := cb.trans (price (d := q) (hp.trans (by apply le_of_eq; ring)))
  refine ⟨F ∪ B ∪ A,union_subset (union_subset hl.1 sb) sa,?_,T,by omega,?_⟩
  · apply (card_union_le ..).trans
    apply (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add sf b)) ca).trans
    apply le_of_eq
    ring
  intro p h ht
  rcases hit p h ht with short|long
  · exact fun _ => ((buy p h _ short).mono subset_union_left).weaken (by linarith [G.nonneg])
  exact long.mono subset_union_right le_rfl

theorem roundEight (G : Graph V) (hn : 0 < n) (hq : 0 < q) (hp : #P ≤ q^4) :
    Round G P (563*n*q) (8*G.W) := by
  obtain ⟨F,hl,sf⟩ := init G q
  have s := scale (m := n) (q := q^3) (k := q^2) (d := q) (by positivity) (by ring)
  obtain ⟨B,sb,cb,T,ct,hit⟩ := endsPhase hl P hn (Nat.pow_pos hq) s
    (supplyEight G F (3*n) hq) (by linarith [G.nonneg])
  have b := price (q := q^3) (m := n) (d := q) (hp.trans (by apply le_of_eq; ring))
  refine ⟨B,sb,cb.trans ?_,T,by omega,?_⟩
  · rw [show #P*(2*(n/q^3)) = 2*(#P*(n/q^3)) by ring]
    rw [mul_assoc 560,mul_assoc 563]
    omega
  intro p h ht reach
  obtain ⟨i,A,Z,path⟩ := geodesic F reach
  have c := (theorem5 hl path (tight_dist G _ _)).trans
    (Nat.mul_le_mul_left 3 (card_le_univ _))
  have hi := (Nat.le_mul_of_pos_right i hq).trans c
  exact (hit p h ht ⟨_,hi,_,_,path⟩).mono Subset.rfl (by linarith) reach

theorem roundFour (G : Graph V) (hn : 0 < n) (hq : 0 < q)
    (hP : #P*j ≤ n*q^2) (hj : n ≤ q^3*((j+1)*q^2)) :
    Round G P (37750275*n*q^2) (4*G.W) := by
  obtain ⟨F,hl,sf⟩ := init G (q^2)
  have s := scale (m := n) (q := q^4) (k := q^2) (d := q^2) (by positivity) (by ring)
  obtain ⟨A,sa,ca,T,ct,hit⟩ := longPhase hl P hn (Nat.pow_pos hq) s
  obtain ⟨B,sb,cb,U,cu,hit'⟩ := endsPhase hl P hn (Nat.pow_pos hq) hj
    (supplyFour G F (n/q^4) _) le_rfl
  have mid : (6144*q^3)^2 * (n/q^4) ≤ 37748736*(n*q^2) := by
    calc
      _ = 37748736 * ((q^4*(n/q^4))*q^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_div_le ..))
  refine ⟨A ∪ B,union_subset sa sb,(card_union_le ..).trans ?_,
    T ∪ U,by have := card_union_le T U; omega,?_⟩
  · rw [show #P*(2*j) = 2*(#P*j) by ring] at cb
    rw [show 1536*q^2*n = 1536*(n*q^2) by ring] at ca
    rw [mul_assoc 37750275]
    omega
  intro p h ht
  rcases hit p h (fun z => ht (mem_union_left _ z)) with short|long
  · exact (hit' p h (fun z => ht (mem_union_right _ z)) short).mono
      subset_union_right (by linarith)
  exact long.mono subset_union_left (by linarith [G.nonneg])

theorem roundFourPairs (G : Graph V) (hn : 0 < n) (hq : 0 < q) (hp : #P ≤ q^7) :
    Round G P (37750275*n*q^2) (4*G.W) :=
  roundFour G hn hq (j := n/q^5)
    (price (hp.trans (by apply le_of_eq; ring)))
    (scale (by positivity) (by ring))

theorem roundFourAll (G : Graph V) (hn : 0 < n) (hq : 0 < q) (h : n ≤ q^5)
    (P : Finset (V × V)) : Round G P (37750275*n*q^2) (4*G.W) :=
  roundFour G hn hq (j := 0) (by simp) (h.trans (by apply le_of_eq; ring))

end WA
