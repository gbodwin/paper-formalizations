import Sampling
namespace BH.Sample
open Finset
open Classical
variable {V I : Type} [Fintype V]

noncomputable def Bad (S : Finset I) (F : I → Finset V) (m : ℕ) :=
  S.biUnion (fun i => univ.filter (fun f : Fin m → V => ∀ j, f j ∉ F i))

theorem high_probability (S : Finset I) (F : I → Finset V) (n l b : ℕ)
    (card : Fintype.card V = n) (size : S.card ≤ n*n*2)
    (large : ∀ i ∈ S, l ≤ (F i).card) (hb : 0 < b) (hit : n ≤ b*l) :
    let q := rounds n + 4*(n.log2+1)
    (Bad S F (b*q)).card*n^4 ≤ n^(b*q) := by
  let q := rounds n + 4*(n.log2+1)
  let m := b*q
  let miss (i : I) := univ.filter (fun f : Fin m → V => ∀ j, f j ∉ F i)
  have count (i : I) (hi : i ∈ S) : (miss i).card ≤ (Fintype.card V-l)^m := by
    let image := (univ : Finset (Fin m → ↥(F i)ᶜ)).image (fun f j => (f j).val)
    have sub : miss i ⊆ image := by
      intro f hf
      have hf' := (mem_filter.mp hf).2
      exact mem_image.mpr ⟨fun j => ⟨f j,mem_compl.mpr (hf' j)⟩,mem_univ _,rfl⟩
    apply (card_le_card sub).trans
    apply card_image_le.trans
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_compl]
    exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (large i hi) _) _

  have ub : (Bad S F m).card ≤ S.card*(n-l)^m := by
    rw [← card]
    exact card_biUnion_le_card_mul _ _ _ count
  have ranks : S.card*n^4 ≤ 2^q := by
    unfold q
    rw [pow_add,mul_comm 4,pow_mul]
    exact Nat.mul_le_mul (size.trans (rounds_large n).le)
      (Nat.pow_le_pow_left Nat.lt_log2_self.le 4)
  have hh := Nat.pow_le_pow_left (block n l b hb hit) q
  rw [mul_pow,← pow_mul,← pow_mul] at hh
  change (Bad S F m).card*n^4 ≤ n^m
  linarith only [Nat.mul_le_mul_right (n^4) ub,Nat.mul_le_mul_right ((n-l)^m) ranks,hh]
end BH.Sample
