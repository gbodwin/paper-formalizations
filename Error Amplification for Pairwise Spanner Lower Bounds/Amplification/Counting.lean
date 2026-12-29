import Amplification.Routes
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open SimpleGraph Finset
namespace Amplification
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {P A : Finset (V × V)}
variable {s t : V}

def localArcs (G : SimpleGraph V) (x : V) (A : Finset (V × V)) :=
  A.filter (fun a => G.Adj x a.1)

lemma Route.local_bound (h : Route G s t A) (x : V) : (localArcs G x A).card ≤ 3 := by
  let d := G.dist t x
  let B : Finset ℕ := {d,d+1,d-1}
  have hc : B.card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ <|
      (card_insert_le _ _).trans (by simp))
  apply le_trans _ hc
  refine card_le_card_of_injOn (fun a => G.dist a.1 t) ?_ ?_
  · intro a ha
    simp only [mem_coe, B, mem_insert, mem_singleton]
    rw [dist_comm]
    exact (mem_filter.mp ha).2.diff_dist_adj
  · exact h.unique.mono (by intro a ha; exact (mem_filter.mp ha).1)

def hit (G : SimpleGraph V) (F : V × V → Finset (V × V)) (P : Finset (V × V)) (x : V) :=
  P.filter fun q => (localArcs G x (F q)).Nonempty

lemma local_sum {F : V × V → Finset (V × V)}
    (h : ∀ q, Route G q.1 q.2 (F q)) (x : V) :
    (localArcs G x (P.biUnion F)).card ≤ (hit G F P x).card * 3 := by
  have sub : localArcs G x (P.biUnion F) ⊆
      (hit G F P x).biUnion (fun q => localArcs G x (F q)) := by
    intro a ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    obtain ⟨q,hq,hf⟩ := mem_biUnion.mp ha
    have he : a ∈ localArcs G x (F q) := mem_filter.mpr ⟨hf,hx⟩
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,a,he⟩,he⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum fun q _ => (h q).local_bound x).trans (by simp)

def out (A : Finset (V × V)) (y : V) := (A.filter fun a => a.1 = y).card

/-- Charge records from light tails to the tail. Heavy tails charge their heads. -/
theorem sparse [Fintype V] (hA : Uses G A) (r : ℕ) (hr : 0 < r)
    (h : ∀ x, (localArcs G x A).card ≤ r ^ 2 * 3) :
    A.card ≤ Fintype.card V * (4*r) := by
  let charge (a : V × V) := if out A a.1 ≤ r then a.1 else a.2
  have bound (x : V) : (A.filter fun a => charge a = x).card ≤ 4*r := by
    let B := univ.filter fun y => G.Adj x y ∧ r < out A y
    have hB : B.card * r ≤ r^2 * 3 := by
      calc
        _ = ∑ _ ∈ B, r := by simp
        _ ≤ ∑ y ∈ B, out A y := sum_le_sum fun y hy => (mem_filter.mp hy).2.2.le
        _ = (A.filter fun a => a.1 ∈ B).card := sum_card_fiberwise_eq_card_filter A B Prod.fst
        _ ≤ (localArcs G x A).card := card_le_card (by
          intro a ha
          obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
          exact mem_filter.mpr ⟨h₁,(mem_filter.mp h₂).2.1⟩)
        _ ≤ _ := h x
    have hb : B.card ≤ 3*r := Nat.le_of_mul_le_mul_right (hB.trans (by ring_nf; exact le_rfl)) hr
    let L := A.filter fun a => a.1 = x ∧ out A x ≤ r
    have hl : L.card ≤ r := by
      by_cases hx : out A x ≤ r
      · simpa only [L, hx, and_true] using (show (A.filter fun a => a.1 = x).card ≤ r from hx)
      · simp [L,hx]
    have sub : (A.filter fun a => charge a = x) ⊆ L ∪ B.image (fun y => (y,x)) := by
      rintro ⟨u,v⟩ ha
      obtain ⟨ha,hc⟩ := mem_filter.mp ha
      simp only [charge] at hc
      split at hc
      · next hle =>
          subst u
          exact mem_union_left _ (mem_filter.mpr ⟨ha,rfl,hle⟩)
      · next hgt =>
          subst v
          exact mem_union_right _ (mem_image.mpr
            ⟨u,mem_filter.mpr ⟨mem_univ _, (hA _ ha).symm, Nat.lt_of_not_le hgt⟩, rfl⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans
      ((Nat.add_le_add hl (card_image_le.trans hb)).trans (by omega)))
  have total := sum_le_sum (s := univ) fun x _ => bound x
  rw [sum_card_fiberwise_eq_card_filter A univ charge] at total
  simpa using total
end
end Amplification
