import VFTEmulators.Implementation
namespace VFTEmulators.Dual
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : Graph V}
  {C : V × V → ℕ} {w : Weight V} {f t T r : ℕ}
local notation "N" => Fintype.card V

abbrev Order (C : V × V → ℕ) := Token C ≃ Fin (Fintype.card (Token C))
def bits (C : V × V → ℕ) := Nat.clog 2 (Fintype.card (Token C))
abbrev Word (C : V × V → ℕ) := Fin (2^bits C)

omit [DecidableEq V] in
theorem word_cap (C : V × V → ℕ) :
    Fintype.card (Word C) ≤ 2 * Fintype.card (Token C) := by
  rw [Fintype.card_fin,bits]
  let u := Fintype.card (Token C)
  by_cases hi : 1 < u
  · have e := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hi
    have pos := Nat.clog_pos (by decide : 1 < 2) hi
    change 2^Nat.clog 2 u ≤ 2*u
    exact (show 2^Nat.clog 2 u = 2*2^(Nat.clog 2 u-1) by
      rw [← pow_succ',Nat.sub_add_cancel pos]).le.trans (Nat.mul_le_mul_left _ e.le)
  have pos : 0 < u := Fintype.card_pos
  change 2^Nat.clog 2 u ≤ 2*u
  rw [show u = 1 by omega]
  decide

def encodeWord (σ : Order C) (a : Token C) : Word C :=
  Fin.castLE (Nat.le_pow_clog (by decide : 1 < 2) _) (σ a)

def readWord (σ : Order C) (z : Word C) : Token C :=
  if h : z.val < Fintype.card (Token C) then σ.symm ⟨z.val,h⟩ else none

omit [DecidableEq V] in
theorem decode_encode (σ : Order C) : Function.LeftInverse (readWord σ) (encodeWord σ) := by
  intro a
  rw [readWord,dite_eq_left (show (encodeWord σ a).val < Fintype.card (Token C) from (σ a).isLt)]
  exact σ.symm_apply_apply a

abbrev BitTape (C : V × V → ℕ) (T r : ℕ) := Tape (Word C) (2*batch C T) r
def output (H : Graph V) (σ : Order C) (T r : ℕ) (a : BitTape C T r) :=
  augment H (b := 2*batch C T) (r := r) (readWord σ ∘ a)

def targets (σ : Order C) (G H : Graph V) (w : Weight V) (f t : ℕ) (i : Index V f) :=
  (box G H w C t i).image (encodeWord σ)

theorem binary_good (σ : Order C) (ht : 0 < t) (hT : 0 < T)
    (h : deferred G H w C f t T) {a : BitTape C T r}
    (good : a ∉ bad (2*batch C T) r (targets σ G H w f t)) :
    Emulator G (output H σ T r a) w f t := by
  apply of_edges ht
  intro F hf x y hx hy g
  rcases h F hf x y hx hy g with short|many
  · exact (antitone subset_union_left _ F x y).trans short
  obtain ⟨code,rfl⟩ := encodable F hf
  have ok : Fintype.card (Word C) ≤ 2*batch C T * (targets σ G H w f t (code,x,y)).card := by
    rw [targets,card_image_of_injective _ (decode_encode σ).injective,box,tokens_size,mul_assoc]
    apply (word_cap C).trans
    apply Nat.mul_le_mul_left
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ _ hT).le.trans (Nat.mul_le_mul_right _ many)
  obtain ⟨i,hit⟩ := hits good _ ok
  obtain ⟨z,m,eq⟩ := mem_image.mp hit
  obtain ⟨p,hp,he⟩ := mem_image.mp m
  obtain ⟨ne,le⟩ := useful_iff.mp (mem_sigma.mp hp).1
  refine (antitone (insert_subset ?_ subset_union_left) _ _ x y).trans le
  apply mem_union_right
  apply mem_biUnion.mpr
  refine ⟨i,mem_univ _,?_⟩
  rw [Function.comp_apply,← eq,decode_encode σ z,← he,oneLink,ite_eq_right ne]
  exact mem_singleton_self _

theorem binary_sample (σ : Order C) (ht : 0 < t) (hT : 0 < T) (hf : 0 < f)
    (h : deferred G H w C f t T) :
    let Ω := BitTape C T (rounds N f)
    ∃ B : Finset Ω, (N+1)^(3*f)*B.card ≤ Fintype.card Ω ∧
      (∀ a : Ω, (output H σ T (rounds N f) a).card ≤ H.card + (2*batch C T)*rounds N f) ∧
      (∀ a ∉ B, Emulator G (output H σ T (rounds N f) a) w f t) := by
  let S := targets σ G H w f t
  have pos : 0 < 2*batch C T := Nat.mul_pos (by decide) (Nat.succ_pos _)
  exact ⟨_,failure_bound S pos hf (index_card V f),
    fun a => augment_size H (b := 2*batch C T) (r := rounds N f) (readWord σ ∘ a),
    fun _ ha => binary_good σ ht hT h ha⟩

end
end VFTEmulators.Dual
