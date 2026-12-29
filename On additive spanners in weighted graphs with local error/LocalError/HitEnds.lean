import LocalError.DemandPlan
namespace LocalError.Pairwise
open Finset Ordered Network DP SimpleGraph
variable {V I : Type} [DecidableEq V] {vs : List V}

def hit (vs : List V) (P : Finset I) (A : I → Finset V)
    (b c t : ℕ) : Finset V × Finset I :=
  let d := 384*c*b
  let (R,S) := roots vs A d P.card d P
  (R,S.filter (fun z => t ≤ c * (A z).card))

theorem hit_spec [Fintype V] (hv : ∀ v, v ∈ vs) (P : Finset I) (A : I → Finset V)
    (b c t : ℕ) (hn : 0 < Fintype.card V) (ht : Fintype.card V ≤ b * t) :
    let (R,Q) := hit vs P A b c t; R.card ≤ 384 * c * b ∧ Q ⊆ P ∧
      384*Q.card ≤ P.card ∧ ∀ z ∈ P, z ∉ Q → t ≤ c * (A z).card → ∃ v ∈ R, v ∈ A z := by
  let R := (roots vs A (384*c*b) P.card (384*c*b) P).1
  let S := (roots vs A (384*c*b) P.card (384*c*b) P).2
  obtain ⟨hR,hS,h,hb⟩ := cover_spec hv A P (384*c*b)
  let Q := S.filter (fun z => t ≤ c * (A z).card)
  have hq : Q ⊆ S := filter_subset _ _
  refine ⟨hR,hq.trans hS,?_,?_⟩
  · have hs : Q.card * t ≤ c * ∑ z ∈ S, (A z).card := by
      have h1 := sum_le_sum (s := Q) (fun z hz => (mem_filter.mp hz).2)
      have h2 := sum_le_sum_of_subset (f := fun z => c * (A z).card) hq
      simpa [mul_sum] using h1.trans h2
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ ≤ b*t*(384*Q.card) := Nat.mul_le_mul_right _ ht
      _ = 384*b*(Q.card*t) := by ring
      _ ≤ 384*b*(c*∑ z ∈ S, (A z).card) := Nat.mul_le_mul_left _ hs
      _ = 384*c*b*(∑ z ∈ S, (A z).card) := by ring
      _ ≤ _ := hb
  · exact fun z hz hq' ht' => h z hz (fun hs => hq' (mem_filter.mpr ⟨hs,ht'⟩))


def active (vs : List V) (P : Finset (V × V)) :=
  (vs.product vs).filter (fun z => decide (z ∈ P))

def readPlan (rows : List ((V × V) × Plan V)) (z : V × V) :=
  match rows.find? (fun a => decide (a.1 = z)) with
  | none => (⟨∅,∅,∅,∅⟩ : Plan V)
  | some a => a.2

def memo (vs : List V) (P : Finset (V × V)) (f : V × V → Plan V) :=
  let rows := (active vs P).map (fun z => (z,f z))
  readPlan rows

theorem memo_spec (hv : ∀ v, v ∈ vs) {P : Finset (V × V)} (f : V × V → Plan V)
    {z : V × V} (hz : z ∈ P) : memo vs P f z = f z := by
  have hm : z ∈ active vs P := List.mem_filter.mpr
    ⟨List.mem_product.mpr ⟨hv _,hv _⟩,decide_eq_true hz⟩
  unfold memo readPlan
  split
  next h =>
    have hh := List.find?_eq_none.mp h (z,f z) (List.mem_map.mpr ⟨z,hm,rfl⟩)
    simp at hh
  next a h =>
    have he : a.1 = z := by simpa using List.find?_some h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    exact congrArg f he

variable [Fintype V] {N : Network V} [DecidableRel N.G.Adj] {w : Sym2 V → ℚ}

theorem cross_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (H : Finset (Sym2 V)) (k : ℕ) (A B : Finset V) :
    let J := (gather vs B (links N.G vs w H k A)).edges
    N.Valid J ∧ J.card ≤ B.card*A.card*k ∧
      ∀ K, H ⊆ K → J ⊆ K → ∀ a ∈ A, ∀ b ∈ B, N.Bridges H K a b k := by
  rw [gather_edges hv,mul_assoc]
  have h (v) := links_spec hv hw H k A v
  refine ⟨validUnion _ (fun v => (h v).1),card_biUnion_le_card_mul _ _ _
    (fun v _ => (h v).2.1),?_⟩
  exact fun K inc sub a ha b hb => (h b).2.2 K inc ((inUnion _ hb).trans sub) a ha
end LocalError.Pairwise
