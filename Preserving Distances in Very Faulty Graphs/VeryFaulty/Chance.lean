import VeryFaulty.Additive
namespace VeryFaulty.Source
open Finset

/-- Uniform finite experiment. At most b/D of the outcomes may fail. -/
def Chance {Ω : Type} [Fintype Ω] (D b : ℕ) (P : Ω → Prop) : Prop :=
  ∃ B : Finset Ω, D*B.card ≤ b*Fintype.card Ω ∧ ∀ ω, ω ∉ B → P ω

namespace Chance
variable {Ω Ψ I : Type} [Fintype Ω] [Fintype Ψ] [Fintype I] {D b c : ℕ}
    {P Q : Ω → Prop}

theorem sure (D b : ℕ) (h : ∀ ω, P ω) : Chance D b P :=
  ⟨∅,by simp,fun ω _ => h ω⟩

theorem mono (h : Chance D b P) (f : ∀ ω, P ω → Q ω) : Chance D b Q := by
  obtain ⟨B,hb,hgood⟩ := h
  exact ⟨B,hb,fun ω hw => f ω (hgood ω hw)⟩

theorem union (hd : 0 < D) (R : I → Ω → Prop) (h : ∀ i, Chance D b (R i)) :
    Chance D (Fintype.card I*b) (fun ω => ∀ i, R i ω) := by
  classical
  choose B hb good using h
  refine ⟨univ.biUnion B,?_,?_⟩
  · have hc := card_biUnion_le_card_mul univ B (b*Fintype.card Ω / D) (fun i _ =>
      (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact hb i))
    rw [card_univ] at hc
    calc
      _ ≤ D*(Fintype.card I*(b*Fintype.card Ω / D)) := Nat.mul_le_mul_left _ hc
      _ = Fintype.card I*(b*Fintype.card Ω / D * D) := by ring
      _ ≤ Fintype.card I*(b*Fintype.card Ω) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  exact fun ω hw i => good i ω (fun h => hw (mem_biUnion.mpr ⟨i,mem_univ _,h⟩))

theorem bind (hd : 0 < D) (h : Chance D b P) (R : Ω × Ψ → Prop)
    (step : ∀ ω, P ω → Chance D c (fun z => R (ω,z))) :
    Chance D (b+c) R := by
  classical
  obtain ⟨B,hb,hgood⟩ := h
  have each (ω : Ω) : Chance D c (fun z : Ψ => P ω → R (ω,z)) := by
    by_cases hw : P ω
    · exact (step ω hw).mono (fun _ hr _ => hr)
    exact sure D c (fun _ hp => (hw hp).elim)
  choose C hc good using each
  let pairs := fun w => (C w).image (Prod.mk w)
  let F := univ.biUnion pairs
  refine ⟨B ×ˢ univ ∪ F,?_,?_⟩
  · have hF : F.card ≤ Fintype.card Ω * (c*Fintype.card Ψ / D) := by
      rw [← card_univ]
      apply card_biUnion_le_card_mul
      intro i _
      exact card_image_le.trans ((Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact hc i))
    calc
      _ ≤ D*((B ×ˢ (univ : Finset Ψ)).card+F.card) := Nat.mul_le_mul_left _ (card_union_le _ _)
      _ = D*B.card*Fintype.card Ψ + D*F.card := by rw [card_product,card_univ]; ring
      _ ≤ b*Fintype.card Ω*Fintype.card Ψ + D*(Fintype.card Ω*(c*Fintype.card Ψ / D)) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hb) (Nat.mul_le_mul_left _ hF)
      _ = b*Fintype.card Ω*Fintype.card Ψ + Fintype.card Ω*(c*Fintype.card Ψ / D * D) := by ring
      _ ≤ b*Fintype.card Ω*Fintype.card Ψ + Fintype.card Ω*(c*Fintype.card Ψ) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) _
      _ = _ := by rw [Fintype.card_prod]; ring
  rintro ⟨ω,z⟩ hz
  exact good ω z (fun h => hz (mem_union_right _ (mem_biUnion.mpr
    ⟨ω,mem_univ _,mem_image_of_mem _ h⟩))) (hgood ω
    (fun h => hz (mem_union_left _ (mem_product.mpr ⟨h,mem_univ _⟩))))

end Chance

abbrev Draw (V : Type) [Fintype V] (r k : ℕ) := Fin ((Fintype.card V/r+1)*k) → V
def sample {V : Type} [DecidableEq V] {p : ℕ} (z : Fin p → V) := univ.image z
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {r k D : ℕ}

theorem sample_success (R : I → Finset V) (hr : 0 < r)
    (ha : D*Fintype.card I ≤ 2^k) (hk : 0 < k) (hn : 0 < Fintype.card V) :
    Chance D 1 (fun z : Draw V r k => ∀ i, r ≤ (R i).card → ∃ x ∈ sample z, x ∈ R i) := by
  classical
  let n := Fintype.card V
  let d := n/r+1
  let p := d*k
  let bad := fun a => (univ : Finset (Fin p → V)).filter fun z =>
    r ≤ (R a).card ∧ ∀ j, z j ∉ R a
  have count (a) : (bad a).card ≤ (n-r)^p := by
    by_cases h : r ≤ (R a).card
    · let f := fun z : Fin p → ↥((R a)ᶜ) => fun i => (z i).val
      have sub : bad a ⊆ univ.image f := by
        intro z hz
        exact mem_image.mpr ⟨fun i => ⟨z i,mem_compl.mpr ((mem_filter.mp hz).2.2 i)⟩,
          mem_univ _,rfl⟩
      apply (card_le_card sub).trans
      apply card_image_le.trans
      rw [card_univ,Fintype.card_fun,Fintype.card_coe,card_compl,Fintype.card_fin]
      exact Nat.pow_le_pow_left (Nat.sub_le_sub_left h _) _
    · simp [bad,h]
  have hm : 2^k*(n-r)^p ≤ n^p := by
    by_cases h : r ≤ n
    · apply miss _ _ _ _ hn h
      unfold d
      rw [Nat.add_mul,one_mul,Nat.mul_comm (n/r)]
      have := Nat.div_add_mod n r
      have := Nat.mod_lt n hr
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ r),zero_pow
        (show p ≠ 0 from Nat.mul_ne_zero (Nat.succ_ne_zero _) hk.ne'),Nat.mul_zero]
      exact Nat.zero_le _
  refine ⟨univ.biUnion bad,?_,?_⟩
  · have h := card_biUnion_le_card_mul univ bad _ (fun i _ => count i)
    rw [card_univ] at h
    rw [one_mul,Fintype.card_fun,Fintype.card_fin]
    apply (Nat.mul_le_mul_left _ h).trans
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ ha).trans hm
  intro z hz i hi
  by_contra! hall
  exact hz (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
    ⟨mem_univ _,hi,fun j => hall (z j) (mem_image_of_mem z (mem_univ j))⟩⟩)
end VeryFaulty.Source
