import ReachabilityPreservers.Transport

namespace ReachabilityPreservers.Rounding
open Finset Thin
variable {V : Type*} [LinearOrder V] {G C : Graph V} {x : LP V} {B r : ℕ}

/-- B is a bound on the number of input edges. The cap prevents large rational
numerators or large denominators from inflating the sampling alphabet. -/
def votes (B : ℕ) (x : LP V) (e : V × V) :=
  min (4*B) (4*B*x.cap e / x.scale) + 1

def mass (B : ℕ) (x : LP V) (G : Graph V) := ∑ e ∈ G, votes B x e

def blocks (B : ℕ) (x : LP V) (G : Graph V) := mass B x G / B + 1

def alphabet (B : ℕ) (x : LP V) (G : Graph V) (pad : ℕ) : Finset (Ticket V) :=
  (G.sigma fun e => range (votes B x e)).disjSum (range pad)

def pad (B : ℕ) (x : LP V) (G : Graph V) := blocks B x G*B - mass B x G

def tapes (B : ℕ) (x : LP V) (G : Graph V) (r : ℕ) :=
  rows (blocks B x G*r) (alphabet B x G (pad B x G))

omit [LinearOrder V] in
theorem pad_eq (h : 0 < B) (x : LP V) (G : Graph V) :
    mass B x G + pad B x G = blocks B x G * B := by
  apply Nat.add_sub_of_le
  rw [blocks,Nat.succ_mul]
  exact (Nat.lt_div_mul_add h).le

omit [LinearOrder V] in
theorem width (x : LP V) (G : Graph V) (B p : ℕ) :
    (alphabet B x G p).card = mass B x G+p := by simp [alphabet,mass,card_sigma]

omit [LinearOrder V] in
theorem peak (h : 0 < B) (l : G.card ≤ B) (x : LP V) :
    blocks B x G ≤ 4*B+2 ∧ (alphabet B x G (pad B x G)).card ≤ (4*B+2)*B := by
  have m : mass B x G ≤ (4*B+1)*B := by
    calc
      _ ≤ ∑ _e ∈ G, (4*B+1) := sum_le_sum fun e _ => Nat.succ_le_succ (min_le_left _ _)
      _ = (4*B+1)*G.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ l
  have t : blocks B x G ≤ 4*B+2 := by
    unfold blocks
    have := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self (mass B x G) B).trans m) h
    omega
  rw [width,pad_eq h]
  exact ⟨t,Nat.mul_le_mul_right _ t⟩

omit [LinearOrder V] in
theorem fee (h : 0 < B) (l : G.card ≤ B) (x : LP V) :
    blocks B x G * x.scale ≤ 4*x.cost G + 2*x.scale := by
  have localFee (e : V × V) (_ : e ∈ G) :
      votes B x e*x.scale ≤ 4*B*x.cap e + x.scale := by
    rw [votes,Nat.succ_mul]
    exact Nat.add_le_add_right ((Nat.mul_le_mul_right _ (min_le_right _ _)).trans
      (Nat.div_mul_le_self _ _)) _
  have m := sum_le_sum localFee
  rw [← sum_mul,sum_add_distrib,← mul_sum,sum_const,Nat.nsmul_eq_mul] at m
  apply Nat.le_of_mul_le_mul_right _ h
  calc
    _ = (mass B x G/B*B)*x.scale + B*x.scale := by unfold blocks; ring
    _ ≤ mass B x G*x.scale+B*x.scale := Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) _
    _ ≤ 4*B*x.cost G+G.card*x.scale+B*x.scale := Nat.add_le_add_right m _
    _ ≤ 4*B*x.cost G+B*x.scale+B*x.scale := by gcongr
    _ = _ := by ring

omit [LinearOrder V] in
theorem popular_cut (pos : 0 < x.scale) (high : x.scale ≤ 4*x.cost C) :
    B ≤ mass B x C := by
  by_cases large : ∃ e ∈ C, 4*B ≤ 4*B*x.cap e / x.scale
  · obtain ⟨e,h,u⟩ := large
    apply le_trans _ (single_le_sum (f := votes B x) (fun _ _ => Nat.zero_le _) h)
    rw [votes,min_eq_left u]
    omega
  push Not at large
  have z (e) (he : e ∈ C) : 4*B*x.cap e ≤ votes B x e*x.scale := by
    rw [votes,min_eq_right (large e he).le,Nat.succ_mul _ x.scale]
    exact (Nat.lt_div_mul_add pos).le
  have t := sum_le_sum z
  rw [← mul_sum,← sum_mul] at t
  apply Nat.le_of_mul_le_mul_right _ pos
  apply (Nat.mul_le_mul_left B high).trans
  rw [← mul_assoc,mul_comm B]
  exact t

theorem subset {y : Fin (blocks B x G*r) → Ticket V} (m : y ∈ tapes B x G r) :
    draw y ⊆ G := by
  apply biUnion_subset.mpr
  intro i _
  have h := Fintype.mem_piFinset.mp m i
  rcases mem_disjSum.mp h with ⟨a,t,z⟩|⟨a,_,z⟩
  · rw [← z,takeEdge]
    exact singleton_subset_iff.mpr (mem_sigma.mp t).1
  rw [← z,takeEdge]
  exact empty_subset _

open scoped Classical in
theorem miss (h : 0 < B) (sub : C ⊆ G) (high : B ≤ mass B x C) (r : ℕ) :
    let R := tapes B x G r
    2^r * (R.filter (fun y => Miss (draw y) C)).card ≤ R.card := by
  let R := tapes B x G r
  have z : (R.filter fun y => Miss (draw y) C) ⊆
      rows (blocks B x G*r) (alphabet B x (G \ C) (pad B x G)) := by
    intro y hy
    obtain ⟨m,l⟩ := mem_filter.mp hy
    apply Fintype.mem_piFinset.mpr
    intro i
    have t := Fintype.mem_piFinset.mp m i
    rcases mem_disjSum.mp t with ⟨a,u,w⟩|⟨a,u,w⟩
    · obtain ⟨f,b⟩ := mem_sigma.mp u
      have q : a.1 ∈ draw y := mem_biUnion.mpr ⟨i,mem_univ _,by rw [← w,takeEdge]; simp⟩
      exact mem_disjSum.mpr (.inl ⟨a,mem_sigma.mpr ⟨mem_sdiff.mpr ⟨f,l _ q⟩,b⟩,w⟩)
    exact mem_disjSum.mpr (.inr ⟨a,u,w⟩)
  apply (Nat.mul_le_mul_left _ (card_le_card z)).trans
  rw [tapes,rows_card,rows_card,width,width,pad_eq h]
  apply half_block _ _ _ (show 0 < blocks B x G from Nat.succ_pos _)
  have t : mass B x (G \ C) + mass B x C = mass B x G := sum_sdiff sub
  have := pad_eq h x G
  omega
end ReachabilityPreservers.Rounding
