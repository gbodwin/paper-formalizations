import Detour.Network
namespace VeryFaulty.Detour
open Finset Node

def chains (d r : ℕ) := (univ : Finset (Group d × Fin r)) ×ˢ range (5*M d r + 1)
def canvas (d r : ℕ) := range (3*K r*d) ×ˢ range (9*K r*d^2)
def nodes (d r : ℕ) : Finset (Node d r) :=
  (range (M d r + 1)).image base ∪
    (chains d r).image (fun (u,t) => enter u t) ∪
    (chains d r).image (fun (u,t) => leave u t) ∪
    (canvas d r).image grid

variable {d r : ℕ}
theorem bmem {t : ℕ} (h : t ≤ M d r) : base t ∈ nodes d r :=
  mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le h)))))
theorem emem (u : Group d × Fin r) {t : ℕ} (h : t ≤ 5*M d r) :
    enter u t ∈ nodes d r :=
  mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr
    ⟨(u,t),mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le h)⟩,rfl⟩)))
theorem lmem (u : Group d × Fin r) {t : ℕ} (h : t ≤ 5*M d r) :
    leave u t ∈ nodes d r :=
  mem_union_left _ (mem_union_right _ (mem_image.mpr
    ⟨(u,t),mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le h)⟩,rfl⟩))
theorem gmem (a : Job d r) (t : ℕ) (h : t ≤ K r) :
    grid (loc a t) ∈ nodes d r := by
  have k := posK a
  have hd : 0 < d := Nat.zero_lt_of_lt a.1.1.isLt
  have ha : slope a.1 ≤ 2*d := by unfold slope; omega
  have xx : X a.1 < d := a.1.2.1.isLt
  have yy : Y a.1 < d^2 := a.1.2.2.isLt
  apply mem_union_right
  apply mem_image_of_mem
  apply mem_product.mpr
  constructor
  · apply mem_range.mpr
    change X a.1 + t*slope a.1 < _
    have := Nat.mul_le_mul h ha
    nlinarith [Nat.le_mul_of_pos_left d k]
  apply mem_range.mpr
  change Y a.1 + w a*slope a.1^2 + t*slope a.1^2 < _
  have hsq := Nat.pow_le_pow_left ha 2
  have bound := Nat.mul_le_mul (show w a + t ≤ 2*K r by have := small a; omega) hsq
  nlinarith [Nat.le_mul_of_pos_left (d^2) k]

theorem count (d r : ℕ) :
    (nodes d r).card ≤ M d r+1 + d^4*r*(5*M d r+1) + d^4*r*(5*M d r+1)
      + 3*K r*d*(9*K r*d^2) := by
  unfold nodes
  refine (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
        card_image_le)) card_image_le |>.trans ?_)
  simp only [chains,canvas,card_range,card_product,card_univ,Fintype.card_prod,
    Fintype.card_fin,Group]
  apply le_of_eq; ring

theorem budget (d : ℕ) (hd : 0 < d) : (nodes d (d^5)).card ≤ 41*d^23 := by
  apply (count _ _).trans
  have l : 1 ≤ d^23 := Nat.pow_pos hd
  have e : d^14 ≤ d^23 := Nat.pow_le_pow_right hd (by decide)
  have t : d^9 ≤ d^23 := Nat.pow_le_pow_right hd (by decide)
  unfold M K
  nlinarith only [l,e,t]

end VeryFaulty.Detour
