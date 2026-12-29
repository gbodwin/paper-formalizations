import VFTEmulators.PairBits
namespace VFTEmulators.Fast
open Finset
variable {n f s : ℕ} {G : Graph (Fin n)} {x y : Fin n}
noncomputable section

def sets (G : Graph (Fin n)) (d : ℕ) (four : Bool) (i : Index (Fin n) f) :=
  ((row G d i.2.1 \ decode i.1) ×ˢ
    (if four then row G d i.2.2 \ decode i.1 else {i.2.2})).image code

theorem large (four : Bool) (c : Fin f → Option (Fin n)) (hc : (decode c).card ≤ f)
    (hx : dense G (s+f) x) (hy : dense G (s+f) y) :
    s^(power four - 1) ≤ (sets G (s+f) four (c,x,y)).card := by
  have remain : ∀ z, dense G (s+f) z → s ≤ (row G (s+f) z \ decode c).card := by
    intro z hz
    apply le_trans _ (le_card_sdiff _ _)
    rw [row,first_card, min_eq_left (le_of_lt hz)]
    omega
  unfold sets
  rw [card_image_of_injective _ code_inj]
  cases four
  · simpa [power] using remain x hx
  · simpa [power,pow_two] using Nat.mul_le_mul (remain x hx) (remain y hy)

theorem stretch (G : Graph (Fin n)) (four : Bool) (hf : 0 < f) (hn : 0 < n)
    (hs : n*f ≤ s^power four) {r : ℕ}
    (w : Coins n (4*block n f s*r))
    (hw : w ∉ bad (4*block n f s) r (sets (f := f) G (s+f) four)) :
    Additive G (result G (s+f) w) f (slack four) := by
  apply dense_suffices (dense G (s+f)) (fun _ _ h l => (retained w (light h l)).2)
  intro F hF x y hx hy dx dy
  obtain ⟨c,rfl⟩ := encodable F hF
  have hp : 0 < power four := by cases four <;> decide
  have he : n*f ≤ s * s^(power four - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp]
    exact hs
  have hi : Fintype.card (Draw n) ≤
      4*block n f s * (sets G (s+f) four (c,x,y)).card := by
    rw [mul_assoc]
    exact (words hn).trans (Nat.mul_le_mul_left _ ((enough hf he).trans
      (Nat.mul_le_mul_left _ (large four c hF dx dy))))
  obtain ⟨i,hit⟩ := hits hw _ hi
  obtain ⟨⟨u,v⟩,hit0,eq⟩ := mem_image.mp hit
  obtain ⟨hu,hv⟩ := mem_product.mp hit0
  obtain ⟨um,uf⟩ := mem_sdiff.mp hu
  obtain ⟨gu,eu⟩ := retained w um
  have link := linked G (s+f) eq.symm
  cases four
  · have e : v = y := mem_singleton.mp hv
    subst v
    simpa [slack] using plus_two hx uf hy gu eu link
  · obtain ⟨vm,vf⟩ := mem_sdiff.mp hv
    obtain ⟨gv,ev⟩ := retained w vm
    simpa [slack] using plus_four hx uf vf hy gu eu gv ev link

def count (n f : ℕ) (four : Bool) := 4*block n f (scale n f four)*rounds n f
def degree (n f : ℕ) (four : Bool) := scale n f four + f
def edgeLimit (n f : ℕ) (four : Bool) := n*degree n f four*(1+24*Nat.clog 2 (n+1))

theorem size (G : Graph (Fin n)) (four : Bool) (hn : 0 < n)
    (w : Coins n (count n f four)) :
    (result G (degree n f four) w).card ≤ edgeLimit n f four := by
  apply (card_union_le ..).trans
  apply (Nat.add_le_add (core_size ..) (added_size w)).trans
  unfold count degree edgeLimit
  unfold degree
  have b := budget (s := scale n f four) (f := f) hn
  linarith only [b]

theorem draw_bound (G : Graph (Fin n)) (four : Bool) (hf : 0 < f) (hfn : f ≤ n) :
    ∃ B : Finset (Coins n (count n f four)),
      (n+1)^(3*f)*B.card ≤ Fintype.card (Coins n (count n f four)) ∧
      ∀ w ∉ B, Additive G (result G (degree n f four) w) f (slack four) := by
  let S := sets (f := f) G (degree n f four) four
  have hb : 0 < 4*block n f (scale n f four) := by unfold block; positivity
  have hi : Fintype.card (Index (Fin n) f) ≤ (n+1)^(f+2) := by
    simpa using index_card (Fin n) f
  exact ⟨_,failure_bound S hb hf hi,
    fun w h => stretch G four hf (hf.trans_le hfn) (scale_exact n f four).1 w h⟩
end
end VFTEmulators.Fast
