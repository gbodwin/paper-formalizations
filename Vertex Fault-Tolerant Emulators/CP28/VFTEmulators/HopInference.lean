import VFTEmulators.HopSearch
import VFTEmulators.HopPrice
namespace VFTEmulators.FullHop
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
open Pt

theorem unitDecision : covered G H unitW 1 5 u v := by
  intro A sz hx hy
  by_contra fail
  have g : Adj G u v := ⟨by decide,by decide⟩
  have h1 := Finder.lemma_4_3 (H:=H) (k:=3) g (by decide) sz hx hy
    (by simpa [unitW] using fail)
  rw [noUV] at h1
  contradiction

theorem transferFails : ¬ covered G H (undirected W) 1 5 u v := by
  intro h1
  have q := nine.trans (h1 F (by decide) (by decide) (by decide))
  unfold undirected W at q
  rw [show fee s(u,v) = 1 by decide] at q
  norm_num at q

def light : Net := G.erase s(b,c)
theorem exactLight : light = G.filter (fun e => W e ≤ W s(u,v)) := by
  ext e
  simp only [light,mem_erase,mem_filter,W,fee,show s(u,v) ≠ s(b,c) by decide,ite_false]
  by_cases m : e = s(b,c) <;> simp [m]
theorem fixedGate : (Finder.capped light H u v 3 1).1 = true := by
  have short : ¬ cost light H unitW F u v ≤ (↑(2*3-1 : ℕ)) := by
    intro bad
    have l : ∀ i j, Adj light i j → undirected W i j ≤ 1 := by
      intro i j m
      have ne := (mem_erase.mp m.2).1
      simp [undirected,W,fee,ne]
    have sub : light ⊆ G := erase_subset _ _
    have q := nine.trans (prefix_price sub l bad)
    norm_num at q
  exact Finder.yes ⟨by decide,by decide⟩ (by decide) (by decide) (by decide) (by decide) short

end
end VFTEmulators.FullHop
