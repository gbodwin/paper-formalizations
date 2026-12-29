import LocalError.BitWord
namespace LocalError.Bits
open Finset Bernoulli
variable {Ω : Type} [Fintype Ω] {m q : ℕ}

def outputs (e : Ω ≃ Fin m) (q : ℕ) (X : Finset Ω) :=
  event (usable e) q (X.image (wordOf e))

theorem outputs_mem (e : Ω ≃ Fin m) (X : Finset Ω) (f : Supply m q) :
    f ∈ outputs e q X ↔ ∃ x ∈ X, (read e q f).1 = some x := by
  rw [outputs,event_mem,← (decode e f).1]
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    refine ⟨x,hx,?_⟩
    cases hr : (read e q f).1 with
    | none => simp [hr] at h
    | some a =>
      rw [hr,Option.map_some] at h
      exact congrArg some (injective e (Option.some.inj h))
  rintro ⟨x,hx,hr⟩
  exact ⟨_,mem_image_of_mem _ hx,by rw [hr];rfl⟩

theorem word_count (e : Ω ≃ Fin m) : (usable e).card = m := by
  rw [usable,card_image_of_injective _ (injective e),card_univ,Fintype.card_congr e,Fintype.card_fin]

theorem uniform (e : Ω ≃ Fin m) (hm : 0 < m) (q : ℕ) (X : Finset Ω) :
    m * (outputs e q X).card = X.card * (outputs e q univ).card := by
  obtain ⟨z,hz⟩ := card_pos.mp (hm.trans_eq (word_count e).symm)
  have hs : X.image (wordOf e) ⊆ usable e := image_mono _ (subset_univ X)
  rw [outputs,outputs,event_card hz hs,event_card hz (show univ.image (wordOf e) ⊆ usable e from Subset.rfl),
    card_image_of_injective _ (injective e),card_image_of_injective _ (injective e),
    card_univ,Fintype.card_congr e,Fintype.card_fin,mul_left_comm]

def exhausted (e : Ω ≃ Fin m) (q : ℕ) : Finset (Supply m q) :=
  univ \ outputs e q univ

theorem exhausted_mem (e : Ω ≃ Fin m) (f : Supply m q) :
    f ∈ exhausted e q ↔ (read e q f).1 = none := by
  simp only [exhausted,mem_sdiff,mem_univ,true_and,outputs_mem]
  cases (read e q f).1 <;> simp

theorem no_word (e : Ω ≃ Fin m) (f : Supply m q) :
    (read e q f).1 = none ↔ ∀ i, f i ∉ usable e := by
  induction q with
  | zero => simp [read]
  | succ q ih =>
    rw [read,Fin.forall_fin_succ]
    cases h : unpack e (f 0) with
    | some x =>
      have hm : f 0 ∈ usable e := mem_image.mpr ⟨x,mem_univ _,((unpack_iff ..).mp h).symm⟩
      simp [hm]
    | none =>
      have hm : f 0 ∉ usable e := by
        intro hh
        obtain ⟨x,_,he⟩ := mem_image.mp hh
        rw [(unpack_iff ..).mpr he.symm] at h
        contradiction
      simp [hm,ih,Fin.tail]

theorem timeout_count (e : Ω ≃ Fin m) (q : ℕ) :
    (exhausted e q).card = (2^width m - m)^q := by
  have h : exhausted e q = Fintype.piFinset (δ := fun _ : Fin q => Word m)
      (fun _ => univ \ usable e) := by
    ext f
    simp only [exhausted_mem,no_word,Fintype.mem_piFinset,mem_sdiff,mem_univ,true_and]
  rw [h,Fintype.card_piFinset]
  simp [card_sdiff_of_subset (subset_univ _),word_count,Word]

def bitReads (e : Ω ≃ Fin m) (f : Supply m q) := width m * (read e q f).2

theorem cost (e : Ω ≃ Fin m) (hm : 0 < m) (q : ℕ) :
    (∀ f : Supply m q, bitReads e f ≤ width m*q) ∧
      (∑ f : Supply m q, bitReads e f) ≤ (2*width m)*Fintype.card (Supply m q) := by
  refine ⟨fun f => Nat.mul_le_mul_left _ (read_le e f),?_⟩
  have he : Fintype.card (Word m) ≤ 2*(usable e).card := by
    simpa [Word,Fintype.card_fun,word_count] using efficient hm
  simp_rw [bitReads,fun f => (decode e (q := q) f).2]
  rw [← mul_sum,Fintype.card_fun,Fintype.card_fin,mul_comm 2,mul_assoc]
  exact Nat.mul_le_mul_left _ (expected _ _ he q)

end LocalError.Bits
