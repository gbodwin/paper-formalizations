import VFTEmulators.HopRun
import VFTEmulators.HopInference
namespace VFTEmulators.FullHop
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
open Pt

variable {d B : ℕ}
def run (B : ℕ) (hd : 0 < d) (t : Length.Tape Pt d 3) :=
  order.foldl (step B (Length.full hd t)) ([],∅)
def tally {α : Type} [Fintype α] (P : α → Prop) := (univ.filter P).card
theorem counted {α : Type} [Fintype α] (P : α → Prop) (x : α) (m : P x) :
    0 < tally P := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,m⟩⟩
def bad (B : ℕ) (hd : 0 < d) :=
  tally (α := Length.Tape Pt d 3)
    fun t => ¬Emulator G (run B hd t).2 (undirected W) 1 5
theorem counterexample (hd : 1 < d) (hb : 4 < B) :
    let pos : 0 < d := Nat.zero_lt_of_lt hd
    Fintype.card Pt = 7 ∧ (∀ i j : Pt, s(i,j) ∈ G → i ≠ j) ∧
    (order.map label).Nodup ∧ (order.map label).toFinset = G ∧
    (order.map label).Pairwise (fun e g => W e ≤ W g) ∧
    pre.foldl (step B (coins hd)) ([],∅) = (initial,H) ∧ s(u,v) ∉ H ∧
    (Finder.algorithm3 G H u v 3 1).1 = false ∧
    covered G H unitW 1 5 u v ∧ ¬covered G H (undirected W) 1 5 u v ∧
    run B pos (selected hd) = (initial,H) ∧
    dist G (undirected W) F u v ≤ 1 ∧ 9 ≤ cost G H (undirected W) F u v ∧
    ¬Emulator G (run B pos (selected hd)).2 (undirected W) 1 5 ∧ 0 < bad B pos ∧
    (Finder.capped (G.filter (fun e => W e ≤ W s(u,v))) H u v 3 1).1 = true := by
  let pos := Nat.zero_lt_of_lt hd
  have r : run B pos (selected hd) = (initial,H) := result hd hb
  have m : ¬Emulator G (run B pos (selected hd)).2 (undirected W) 1 5 := by rw [r];exact fails
  have q : 0 < bad B pos := counted (fun t => ¬Emulator G (run B pos t).2 (undirected W) 1 5)
    (selected hd) m
  exact ⟨by decide,simple,unique,rfl,sorted,firstEight hd hb,by decide,noUV,unitDecision,
    transferFails,r,one,nine,m,q,by rw [← exactLight];exact fixedGate⟩

end
end VFTEmulators.FullHop
