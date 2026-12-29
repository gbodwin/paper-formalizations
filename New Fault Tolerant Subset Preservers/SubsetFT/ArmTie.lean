import SubsetFT.ArmInput
import SubsetFT.Single
namespace SubsetFT.ArmTie
open Rect Scale Review Attach
set_option synthInstance.maxSize 4000
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Section 5.2, lines 994–1022. q₁,q₂,q₃ = 9,10,11. One copy, three
arms on 2,4,6 vertices, respectively. Old vertices retain their labels. -/
def old (x : Fin 9) : Fin 18 := ⟨x.val,by omega⟩
def stem : Edges 18 := [(0,1),(1,2),(2,3),(3,4)]
def branch : Edges 18 := [(4,5),(4,7)]
def spine : Edges 18 := [(9,10),(10,11)]
def one : Edges 18 := [(9,5)]
def two : Edges 18 := [(10,13),(13,12),(12,6)]
def three : Edges 18 := [(11,17),(17,16),(16,15),(15,14),(14,7)]
def retained : Edges 18 := stem ++ branch ++ spine ++ one ++ three
def edges : Edges 18 := retained ++ [(4,8),(8,6)] ++ two
abbrev big := link edges
abbrev kept := link retained
abbrev terminals : List (Fin 18) := [0,11]

theorem geometry : Shape false big ∧ Shape false kept ∧ Sub kept big ∧
    (∀ u v, big (old u) (old v) ↔ base u v) ∧
    one.length+1 = 2*1*1 ∧ two.length+1 = 2*2*1 ∧ three.length+1 = 2*3*1 ∧
    terminals.length = 2*1 := by
  refine ⟨⟨by simp,fun _ => ⟨symmetric _,by decide +kernel⟩⟩,
    ⟨by simp,fun _ => ⟨symmetric _,by decide +kernel⟩⟩,?_,by decide +kernel,rfl,rfl,rfl,rfl⟩
  exact show ∀ u v, kept u v → big u v by decide +kernel

def fast := label (n := 18) [0,1,2,3,4,5,6,5,5,6,7,8,7,8,6,7,8,9]
def slow (a b c : Nat) := label (n := 18) [0,1,2,3,4,a,6,5,5,b,c,10,7,8,6,7,8,9]
abbrev short (H : Rel 18) := H 4 5 ∧ H 5 9 ∧ H 9 10 ∧ H 10 11
variable {H : Rel 18} {d : Nat}

theorem eight (sub : Sub H big) (q : Walk H (unit 18) 0 11 d) : 8 ≤ d := by
  have z := lower fast (G := big) (by decide +kernel) (q.mono sub)
  exact Nat.zero_add d ▸ (show 8 ≤ 0 + d from z)

/-- Dual distance labels for each possible missing arc in the short branch.
Only the indicated orientation needs to be absent. -/
theorem ten (sub : Sub H big) (missing : ¬short H) (q : Walk H (unit 18) 0 11 d) :
    10 ≤ d := by
  have test (a b c : Nat) (i j : Fin 18) (absent : ¬H i j)
      (h : ∀ u v, big u v → (u,v) ≠ (i,j) → slow a b c v ≤ slow a b c u + 1) :
      10 ≤ d := by
    have z := lower (slow a b c) (G := H) (by
      intro u v e
      apply h u v (sub e)
      rintro eq
      cases eq
      exact absent e) q
    exact Nat.zero_add d ▸ (show 10 ≤ 0 + d from z)
  by_cases e : H 4 5
  · by_cases g : H 5 9
    · by_cases h : H 9 10
      · exact test 5 6 7 10 11 (fun k => missing ⟨e,g,h,k⟩) (by decide +kernel)
      · exact test 5 6 9 9 10 h (by decide +kernel)
    · exact test 5 8 9 5 9 g (by decide +kernel)
  · exact test 7 8 9 4 5 e (by decide +kernel)

theorem reverseCut {L : Edges 18} {f : Fault 18} (hf : General false f)
    {s t} (q : Walk (cut (link L) f) (unit 18) s t d) :
    Walk (cut (link L) f) (unit 18) t s d := by
  apply q.flip.mono
  intro i j e
  refine ⟨symmetric _ e.1,?_⟩
  have ok : live f j i := e.2
  cases f <;> simp [General,single,live] at hf ok ⊢
  · exact ⟨ok.2,ok.1⟩
  · exact ⟨fun a b => ok.2 b a,fun a b => ok.1 b a⟩

abbrev failed := cut big (.vertex 9)
def middle : List (Fin 18) := [10,13,12,6,8,4,3,2,1,0]
def bypass : List (Fin 18) := [17,16,15,14,7,4,3,2,1,0]

/-- Lines 1051–1054 fail with j=2. Both displayed lists after the root
are simple shortest paths, but the second avoids both q₂ and its leaf. -/
theorem tie : route failed (unit 18) 0 11 middle 10 ∧
    route failed (unit 18) 0 11 bypass 10 ∧ (11::middle).Nodup ∧ (11::bypass).Nodup ∧
    10 ∉ 11::bypass ∧ 6 ∉ 11::bypass ∧ Best failed (unit 18) 11 0 10 := by
  have r : route failed (unit 18) 0 11 bypass 10 := by
    apply path (l := bypass)
    simp only [chain,bypass,failed,cut,live]
    decide +kernel
  refine ⟨?_,r,by decide,by decide,by decide,by decide,list_to_walk r,?_⟩
  · apply path (l := middle)
    simp only [chain,middle,failed,cut,live]
    decide +kernel
  · intro c q
    exact ten (H := failed) (fun _ _ e => e.1) (fun h => h.2.1.2.2 rfl)
      (reverseCut (by left; rfl) q)

end SubsetFT.ArmTie
