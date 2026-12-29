import VFTEmulators.Sampling

namespace VFTEmulators
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {d k f : ℕ}

def survive (c : Fin d) (S : Finset V) :=
  univ.filter (fun w : V → Fin d => ∀ x ∈ S, w x = c)

theorem survive_count (c : Fin d) (S : Finset V) :
    (survive c S).card = d^(Fintype.card V-S.card) := by
  let pack : ↥(survive c S) → (↥(Sᶜ) → Fin d) := fun a x => a.val x
  have hi : Function.Injective pack := by
    intro a b h
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · exact ((mem_filter.mp a.property).2 x hx).trans ((mem_filter.mp b.property).2 x hx).symm
    exact congrFun h ⟨x,mem_compl.mpr hx⟩
  have hs : Function.Surjective pack := by
    intro w
    let z := fun x : V => if h : x ∈ S then c else w ⟨x,mem_compl.mpr h⟩
    have hz : z ∈ survive c S :=
      mem_filter.mpr ⟨mem_univ _,fun x hx => by simp [z,hx]⟩
    refine ⟨⟨z,hz⟩,?_⟩
    funext x
    simp [pack,z,mem_compl.mp x.property]
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,card_compl]
    using Fintype.card_congr (Equiv.ofBijective pack ⟨hi,hs⟩)

theorem survive_mul (c : Fin d) {S T : Finset V} {j : ℕ} (h : T.card = S.card+j) :
    d^j * (survive c T).card = (survive c S).card := by
  have ht := T.card_le_univ
  rw [survive_count,survive_count,← pow_add,show j+(Fintype.card V-T.card) =
    Fintype.card V-S.card by omega]

theorem survive_union (c : Fin d) (S : Finset V) (P : Finset (Finset V)) (j : ℕ)
    (h : ∀ T ∈ P, T.card = S.card+j) :
    d^j * (P.biUnion (survive c)).card ≤ P.card * (survive c S).card := by
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum]
  refine le_of_eq ((sum_congr rfl (g := fun _ => (survive c S).card)
    (fun t ht => survive_mul c (h t ht))).trans ?_)
  rw [sum_const,Nat.nsmul_eq_mul]

def cleanEvent (c : Fin d) (S F : Finset V) (P : Fin k → Finset (Finset V)) :=
  survive c S \ ((F.biUnion fun x => survive c (insert x S)) ∪
    univ.biUnion fun j => (P j).biUnion (survive c))

theorem lemma_3_7 (c : Fin d) (S F : Finset V) (P : Fin k → Finset (Finset V))
    (hk : 0 < k) (hf : F.card ≤ f) (hd : 4*f ≤ d) (dis : Disjoint F S)
    (hp : ∀ j, 4*k*(P j).card ≤ d^j.val)
    (nodes : ∀ j, ∀ T ∈ P j, T.card = S.card+j.val) :
    (survive c S).card ≤ 2 * (cleanEvent c S F P).card := by
  have pos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) c.isLt
  let a := (survive c S).card
  let B := F.biUnion fun x => survive c (insert x S)
  let C := fun j => (P j).biUnion (survive c)
  have fb : 4*B.card ≤ a := by
    have le : d * B.card ≤ F.card * a := by
      refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
      rw [mul_sum]
      refine le_of_eq ((sum_congr rfl (g := fun _ => a) (fun t ht => ?_)).trans ?_)
      · simpa only [pow_one] using survive_mul c (S := S) (j := 1)
          (card_insert_of_notMem (disjoint_left.mp dis ht))
      · rw [sum_const,Nat.nsmul_eq_mul]
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = 4*(d*B.card) := by ring
      _ ≤ 4*(F.card*a) := Nat.mul_le_mul_left _ le
      _ = 4*F.card*a := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hf).trans hd)
  have each : ∀ j, 4*k*(C j).card ≤ a := by
    intro j
    apply Nat.le_of_mul_le_mul_left _ (pow_pos pos j.val)
    calc
      _ = 4*k*(d^j.val*(C j).card) := by ring
      _ ≤ 4*k*((P j).card*a) := Nat.mul_le_mul_left _ (survive_union c S (P j) j.val (nodes j))
      _ = 4*k*(P j).card*a := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (hp j)
  have pb : 4*(univ.biUnion C).card ≤ a := by
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [← mul_assoc,mul_comm k]
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    simpa [Nat.nsmul_eq_mul] using sum_le_sum (s := univ) (fun j _ => each j)
  have u := card_union_le B (univ.biUnion C)
  have sd := le_card_sdiff (B ∪ univ.biUnion C) (survive c S)
  change a ≤ 2*((survive c S) \ (B ∪ univ.biUnion C)).card
  unfold a at *
  omega

end
end VFTEmulators
