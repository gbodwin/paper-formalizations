import Mathlib.Algebra.BigOperators.Ring.Finset
import PartialEFT.Weak
import Mathlib.Data.Fintype.BigOperators

namespace PartialEFT.Graph
open Finset
variable {E X V : Type} [LinearOrder E] {q : ℕ}

def survive (a : Fin q) (c : E → Fin q) (S : Finset E) := ∀ e ∈ S, c e = a

instance (a : Fin q) (c : E → Fin q) (S : Finset E) : Decidable (survive a c S) := by
  unfold survive
  infer_instance

def alive (a : Fin q) (c : E → Fin q) (S : Finset X) (T : X → Finset E) :=
  S.filter (fun x => survive a c (T x))

section
variable [Fintype E]

theorem fibers (a : Fin q) (T : Finset E) :
    (univ.filter (fun c : E → Fin q => survive a c T)).card * q^T.card = q^Fintype.card E := by
  let A (e : E) : Finset (Fin q) := if e ∈ T then {a} else univ
  have eq : univ.filter (fun c : E → Fin q => survive a c T) = Fintype.piFinset A := by
    apply Finset.ext; intro c
    rw [Finset.mem_filter,and_iff_right (Finset.mem_univ _),Fintype.mem_piFinset]; unfold survive
    constructor
    · intro h e
      by_cases he : e ∈ T
      · simp [A,he,h e he]
      · simp [A,he]
    · intro h e he
      simpa [A,he] using h e
  have m : q^T.card = ∏ e : E, if e ∈ T then q else 1 := by
    rw [← prod_filter]
    simp
  rw [eq,Fintype.card_piFinset,m,← prod_mul_distrib]
  calc
    _ = ∏ _e : E, q := prod_congr rfl fun e _ => by
      by_cases h : e ∈ T <;> simp [A,h]
    _ = _ := by simp

theorem mass (a : Fin q) (S : Finset X) (T : X → Finset E) (j : ℕ)
    (size : ∀ x ∈ S, (T x).card = j) :
    (∑ c : E → Fin q, (alive a c S T).card) * q^j = S.card * q^Fintype.card E := by
  have swap : (∑ c : E → Fin q, (alive a c S T).card) =
      ∑ x ∈ S, (univ.filter (fun c : E → Fin q => survive a c (T x))).card := by
    unfold alive
    have counteq {Y : Type} (D : Finset Y) (P : Y → Prop) [DecidablePred P] :
        (D.filter P).card = ∑ y ∈ D, if P y then 1 else 0 := by simp
    simp_rw [counteq]
    rw [sum_comm]
  rw [swap,sum_mul]
  calc
    _ = ∑ _x ∈ S, q^Fintype.card E := sum_congr rfl fun x hx => by
      rw [← size x hx]; exact fibers a _
    _ = _ := by simp

end

variable [Fintype V] {H : Finset E} {B : Finset (E × E)} {G : Graph V E} {k : ℕ}

theorem sample_bound (G : Graph V E) (H : Finset E) (B : Finset (E × E))
    (hn : 0 < Fintype.card V) (hk : 0 < k)
    (C : Finset (List E)) (cover : ∀ p, (∃ s t, G.Paths H B s t k p) → p ∈ C)
    (a : Fin q) (c : E → Fin q) :
    (alive a c H (fun e => {e})).card ≤ k*Fintype.card V +
      (alive a c C List.toFinset).card + (alive a c B (fun z => {z.1,z.2})).card := by
  let D := alive a c H (fun e => {e})
  let R := (alive a c B (fun z => {z.1,z.2})).image Prod.fst
  apply (card_le_card_sdiff_add_card (s := D) (t := R)).trans
  apply Nat.add_le_add _ card_image_le
  apply G.lemma43_bound hn hk
  rintro p ⟨⟨s,t,w⟩,sub,n,alt,len⟩
  have col : ∀ d ∈ p, c d = a := fun d hd =>
    (mem_filter.mp (mem_sdiff.mp (sub d hd)).1).2 _ (mem_singleton_self _)
  have free : Free B p := by
    intro e he d hd h
    apply (mem_sdiff.mp (sub e he)).2
    refine mem_image.mpr ⟨(e,d),mem_filter.mpr ⟨h,?_⟩,rfl⟩
    simp [survive,col e he,col d hd]
  exact mem_filter.mpr ⟨cover _ ⟨s,t,⟨w,fun d hd =>
    (mem_filter.mp (mem_sdiff.mp (sub d hd)).1).1,n,free,alt⟩,len⟩,
    fun e he => col e (List.mem_toFinset.mp he)⟩


variable [Fintype E]

theorem expectation (G : Graph V E) (H : Finset E) (B : Finset (E × E))
    (hn : 0 < Fintype.card V) (hk : 0 < k) (hB : ∀ z ∈ B, z.1 ≠ z.2)
    (C : Finset (List E)) (cover : ∀ p, (∃ s t, G.Paths H B s t k p) → p ∈ C)
    (size : ∀ p ∈ C, p.toFinset.card = k) (hq : 0 < q) :
    H.card * q * q^k ≤ k*Fintype.card V * q^2 * q^k + C.card * q^2 + B.card * q^k := by
  let a : Fin q := ⟨0,hq⟩
  have sum := sum_le_sum (s := univ) (fun c _ => G.sample_bound H B hn hk C cover a c)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fun,
      Fintype.card_fin] at sum
  have mh := mass a H (fun e => {e}) 1 (by simp)
  rw [pow_one] at mh
  have mb := mass a B (fun z => {z.1,z.2}) 2 (fun z hz => by simp [hB z hz])
  have mc := mass a C List.toFinset k size
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hq (Fintype.card E))
  calc
    _ = ((∑ c, (alive a c H (fun e => {e})).card) * q) * q * q^k := by rw [mh]; ring
    _ ≤ _ := Nat.mul_le_mul_right (q^k) (Nat.mul_le_mul_right q (Nat.mul_le_mul_right q sum))
    _ = (k*Fintype.card V * q^2 * q^k + C.card * q^2 + B.card * q^k) *
        q^Fintype.card E := by
      rw [add_mul, add_mul, add_mul, add_mul, add_mul, add_mul]
      ring_nf at mb mc ⊢
      grind

end PartialEFT.Graph
