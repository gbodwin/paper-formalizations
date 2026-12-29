import Obstacle.Glue
namespace VeryFaulty.Unit.AB
open Fintype Matching Tracks Corridor
set_option exponentiation.threshold 5000
abbrev Starts (h : ℕ) := Box 25 (h^19)
abbrev Points (h : ℕ) := Grid 25 (h^19) h
abbrev Copies (h : ℕ) := Fin (h^267)
abbrev Dirs (h : ℕ) := Fin (h^365)
abbrev CoreV (h : ℕ) := N (Starts h) (Points h) (Dirs h) (Copies h) h

variable {h : ℕ}

theorem counts (hh : 2^60 ≤ h) :
    card (Starts h) = h^475 ∧ h^500 ≤ card (Points h) ∧ card (Points h) ≤ 2^25*h^500 := by
  simp only [Starts,Points,Grid,Box,card_fun,card_fin]
  have lo : h*h^19 ≤ (h+1)*h^19 := Nat.mul_le_mul_right _ (by omega)
  have hi : (h+1)*h^19 ≤ 2*h*h^19 := Nat.mul_le_mul_right _ (by omega)
  refine ⟨by ring,?_,?_⟩
  · exact le_trans (by ring_nf; exact le_rfl : h^500 ≤ (h*h^19)^25) (Nat.pow_le_pow_left lo _)
  · exact le_trans (Nat.pow_le_pow_left hi _) (by ring_nf; exact le_rfl)

theorem room (hh : 2^60 ≤ h) : card (CoreV h) ≤ h^1902 := by
  obtain ⟨hs,_,hp⟩ := counts hh
  have h1 : 1 < h := by omega
  have ha : h^267*h^365+1 ≤ 2*h^632 := by
    rw [← pow_add]; norm_num
    have : 0 < h^632 := by positivity
    omega
  have hb : h+1 ≤ 2*h := by omega
  simp only [CoreV,N,Port,Joint,Node,Lane,card_sum,card_prod,card_option,card_bool,card_fin,
    hs,Copies,Dirs]
  calc
    _ ≤ (h^267*(2*h*(2^25*h^500*(2^25*h^500))) + h^267*(h*(2^25*h^500*(2^25*h^500))))*
        (2*(2*h^632)) + 2*(h^267*(h*(h^475*(2^25*h^500*h^365))))*(6*h) := by gcongr
    _ = 12*2^50*h^1900 + 12*2^25*h^1609 := by ring
    _ ≤ 12*2^50*h^1900 + 12*2^25*h^1900 := by gcongr; omega
    _ = (12*2^50 + 12*2^25)*h^1900 := by ring
    _ ≤ h^2*h^1900 := Nat.mul_le_mul_right _ (le_trans (by omega : 12*2^50 + 12*2^25 ≤ h)
      (Nat.le_pow (by decide)))
    _ = _ := by ring

theorem rates (hh : 2^60 ≤ h) :
    card (Starts h × Starts h) = h^950 ∧
    h^1267 ≤ card (Copies h × Points h × Points h) ∧
    card (Copies h × Points h × Points h) ≤ 2^50*h^1267 ∧
    card (RouteId (Starts h) (Dirs h) (Copies h)) = h^1947 := by
  obtain ⟨hs,hp,hq⟩ := counts hh
  simp only [RouteId,card_prod,hs,Dirs,Copies,card_fin]
  refine ⟨by ring,?_,?_,by ring⟩
  · calc
      _ = h^267*(h^500*h^500) := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ h^267*(2^25*h^500*(2^25*h^500)) := by gcongr
      _ = _ := by ring
end VeryFaulty.Unit.AB
