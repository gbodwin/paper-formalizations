import Switch.Split
import Switch.Realize
namespace VeryFaulty.Unit.Switch
open Fintype Matching AB Tracks
set_option synthInstance.maxSize 8192
set_option exponentiation.threshold 200000
set_option maxHeartbeats 1200000
variable {h : ℕ}

abbrev West (h : ℕ) := Fin (h^9999)
abbrev East (h : ℕ) := Fin (h^24999)
abbrev Base (h : ℕ) := Box (103+253) (Wide (h^100) (h^2))
abbrev End (h : ℕ) := Grid (103+253) (Wide (h^100) (h^2)) (h^2)

theorem sphereSize (hh : 2^712 ≤ h) {d k : ℕ} (sm : d ≤ 253) (fit : 201+k < 100*d) :
    (d*(h^100)^2+1)*card (Fin (h^k)) < (h^100)^d := by
  rw [card_fin]
  have hn : 1 < h := by omega
  calc
    _ ≤ ((d+1)*(h^100)^2)*h^k := by
      have : 0 < (h^100)^2 := by positivity
      apply Nat.mul_le_mul_right; rw [Nat.succ_mul]; omega
    _ ≤ (h*(h^100)^2)*h^k := by gcongr; omega
    _ = h^(201+k) := by ring
    _ < _ := by rw [← pow_mul]; exact Nat.pow_lt_pow_right hn fit

theorem geom (hh : 2^712 ≤ h) {R : Type} [Fintype R] (hr : card R ≤ h^35000) :
    Nonempty (Geometry R (West h) (East h) (Base h) (End h) (h^2)) := by
  obtain ⟨u,hu⟩ := sphere (sphereSize hh (d := 103) (k := 9999) (by decide) (by decide))
  obtain ⟨v,hv⟩ := sphere (sphereSize hh (d := 253) (k := 24999) (by decide) (by decide))
  have hw : card R ≤ card (Box (103+253) (h^100)) := by
    simp only [Box,card_fun,card_fin,← pow_mul]
    exact hr.trans (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le hw
  exact splitBox u v w hu hv

theorem sizes (hh : 2^712 ≤ h) : card (Base h) ≤ h^37025 ∧ card (End h) ≤ h^37025 := by
  simp only [Base,End,Grid,Wide,Box,card_fun,card_fin]
  have hp : 0 < h := by omega
  have lo : h^2+1 ≤ 2*h^2 := by have : 0 < h^2 := by positivity
                                omega
  suffices e : ((h^2+1)*((h^2+1)*h^100))^(103+253) ≤ h^37025 from
    ⟨le_trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) _) e,e⟩
  calc
    _ ≤ ((2*h^2)*((2*h^2)*h^100))^(103+253) := by gcongr
    _ = 2^712*h^37024 := by ring
    _ ≤ h*h^37024 := Nat.mul_le_mul_right _ hh
    _ = _ := by ring

theorem innerSize (hh : 2^712 ≤ h) {C : Type} [Fintype C] (hc : card C ≤ h^35000) :
    card (Vert C (Base h) (End h) (West h) (East h) (h^2)) ≤ h^179055 := by
  obtain ⟨hs,hp⟩ := sizes hh
  have hn : 1 < h := by omega
  have lo : h^2+1 ≤ 2*h^2 := by have : 0 < h^2 := by positivity
                                omega
  have a : card (West h)*card (East h) ≤ h^34998 := by
    simp only [West,East,card_fin,← pow_add]; exact le_rfl
  have b : card (West h)*card (East h)+1 ≤ 2*h^34998 := by
    have : 0 < h^34998 := by positivity
    omega
  simp only [West,East,card_fin] at a b
  simp only [Vert,Sq,AB.N,Port,Joint,Corridor.Node,Lane,card_sum,card_prod,card_option,
    card_bool,card_fin,one_mul]
  calc
    _ ≤ h^70000 * (((2*h^2)*(h^37025*h^37025)+h^2*(h^37025*h^37025))*(2*(2*h^34998))+
      2*(h^2*(h^37025*(h^37025*h^34998)))*(6*h^2)) := by
        have hcc : card C * card C ≤ h^70000 :=
          (Nat.mul_le_mul hc hc).trans (by rw [← pow_add])
        gcongr
    _ = 12*h^179050 + 12*h^179052 := by ring
    _ ≤ 12*h^179052 + 12*h^179052 := by gcongr; omega
    _ = 24*h^179052 := by ring
    _ ≤ h*h^179052 := Nat.mul_le_mul_right _ (by omega)
    _ = h^179053 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem budget (hh : 2^712 ≤ h) {C R U : Type} [Fintype C] [Fintype R] [Fintype U]
    (hc : card C ≤ h^35000) (hr : card R ≤ h^35000) (hu : card U = h^35000) :
    card (Total C R U (West h) (East h) (Base h) (End h) (h^2)) ≤ h^179056 := by
  have h1 : 1 < h := by omega
  have vc := innerSize hh hc
  obtain ⟨hs,hp⟩ := sizes hh
  have ha : h^9999 ≤ h^24999 := Nat.pow_le_pow_right (by omega) (by decide)
  simp only [Total,Gate.Outer,Gate.Inner,Shell.N,Corridor.Node,Entry,Sq,card_sum,card_prod,
    West,East,card_fin,hu] at vc ⊢
  let A := h^35000*h^24999
  let B := h^35000*h^37025
  let D := h^35000*(h^35000*h^24999)
  calc
    _ ≤ (A*A+A*A + (B*A+B*A+h^179055 + (B*D+B*D)*h^2)) + (D*A+D*A)*h^2 := by
        unfold A B D
        gcongr
    _ = 2*h^119998 + 2*h^132024 + h^179055 + 2*h^167026 + 2*h^155000 := by
      unfold A B D; ring
    _ ≤ 2*h^179055 + 2*h^179055 + h^179055 + 2*h^179055 + 2*h^179055 := by
      gcongr <;> omega
    _ = 9*h^179055 := by ring
    _ ≤ h*h^179055 := Nat.mul_le_mul_right _ (by omega)
    _ = h^179056 := by ring

def arm (g : ℕ) := 6*g^2+4*g+g/2+1

theorem evenFit {g : ℕ} (e : 2 ∣ g) :
    Gate.span (AB.dist g) g + g = arm g+1+1+(arm g+1) ∧
    arm g+1+1 ≤ Gate.span (AB.dist g) g := by
  have eq : Gate.span (AB.dist g) g = 12*g^2+8*g+5 := by
    unfold Gate.span Shell.len AB.dist; ring
  rw [eq]; unfold arm; omega

theorem expandedBudget (hh : 2^712 ≤ h) {C R U : Type} [Fintype C] [Fintype R] [Fintype U]
    (hc : card C ≤ h^35000) (hr : card R ≤ h^35000) (hu : card U = h^35000) :
    card (Expanded C R U (West h) (East h) (Base h) (End h) (h^2) (arm (h^2))) ≤ h^180000 := by
  have h1 : 1 < h := by omega
  have vc := budget hh hc hr hu
  have a : arm (h^2) ≤ 12*h^4 := by
    have : h^2 ≤ h^4 := Nat.pow_le_pow_right (by omega) (by decide)
    have : 0 < h^4 := by positivity
    unfold arm; rw [← pow_mul,show 2*2=4 by decide]; omega
  have ha : h^9999 ≤ h^24999 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold Expanded Bypass.N Corridor.Node
  rw [card_sum,card_sum,card_bool,card_prod,card_fin,card_sum (α := Sq (U × West h))]
  have z : card (Sq (U × West h)) + card (Sq (U × East h)) ≤ 2*h^119998 := by
    simp only [Sq,West,East,card_fin,card_prod,hu]
    calc
      _ ≤ h^35000*h^24999*(h^35000*h^24999)+h^35000*h^24999*(h^35000*h^24999) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ h^179056 + 2 + 2*h^119998*(12*h^4) :=
      Nat.add_le_add (Nat.add_le_add_right vc 2) (Nat.mul_le_mul z a)
    _ = h^179056 + 2 + 24*h^120002 := by ring
    _ ≤ 27*h^179056 := by
      have : h^120002 ≤ h^179056 := Nat.pow_le_pow_right (by omega) (by decide)
      have : 0 < h^179056 := by positivity
      omega
    _ ≤ h*h^179056 := Nat.mul_le_mul_right _ (by omega)
    _ = h^179057 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
end VeryFaulty.Unit.Switch
