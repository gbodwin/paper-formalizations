import Directed.Counts
namespace Directed.Cost
open Program Witness Finset
variable {V : Type} [LinearOrder V] [Fintype V] (G : V → V → Prop) [DecidableRel G]
    (L : ℚ) (coin : Tape)

def searchCap (n : ℕ) := n^2 + (n+1)*pathsPer n (n^2)
def probeCap (n : ℕ) := (n+1)*testsPer n (n^2) ((n+1)^2)

/-- The first counter counts best calls and the second counts accept probes.
The small branch uses neither, even when the size bound is slack. -/
def meter : Finset V × ℕ × ℕ :=
  let n := Fintype.card V
  let m := depth n
  let A := (4:ℚ)^m
  if L^3 ≤ (n:ℚ)*(32*A)^3 then (smallCut V L coin,0,0) else
    let p := params n L A
    let F := 96*(A*(1/L))*n*((↑(m^2:ℕ):ℚ)+1)*2^(4*m) / (p.1*p.2*(1/L)^2)
    let S := demands G L
    let y := tally G S.get (1/L) F (m^2) coin m univ (fun _ _ => 1/L) (1/L)
    (univ \ y.1,n^2+y.2.1,y.2.2)

theorem meter_spec :
    let z := meter G L coin
    z.1 = cut G L coin ∧ z.2.1 ≤ searchCap (Fintype.card V) ∧
    z.2.2 ≤ probeCap (Fintype.card V) := by
  let n := Fintype.card V
  let m := depth n
  let A := (4:ℚ)^m
  let p := params n L A
  let F := 96*(A*(1/L))*n*((↑(m^2:ℕ):ℚ)+1)*2^(4*m) / (p.1*p.2*(1/L)^2)
  let S := demands G L
  have hS : Fintype.card (Fin S.length) ≤ n^2 := by
    rw [Fintype.card_fin]
    unfold S demands
    refine (List.length_filter_le _ _).trans ?_
    simp [n,sq,List.length_product]
  have hm := depth_limit n
  dsimp only [meter,cut,construct,compute]
  split
  · simp
  obtain ⟨he,hp,hq⟩ := tally_spec G S.get univ (fun _ _ => 1/L) (1/L) (1/L) F (m^2) m coin
  refine ⟨congrArg (fun t => univ \ t) he,Nat.add_le_add_left (hp.trans ?_) _,hq.trans ?_⟩
  · unfold pathsPer
    gcongr
  · unfold probeCap testsPer
    gcongr

theorem measured_cut (hl : 1 ≤ L) (hn : L ≤ (Fintype.card V:ℚ)) :
    let z := meter G L coin
    let n := Fintype.card V
    Transversal G L z.1 ∧ (z.1.card:ℚ)^2 ≤ ((n:ℚ)/L)^3*((2:ℚ)^(45*depth n))^2 ∧
    z.2.1 ≤ searchCap n ∧ z.2.2 ≤ probeCap n := by
  obtain ⟨he,h⟩ := meter_spec G L coin
  obtain ⟨ha,hb⟩ := cut_spec G coin hl hn
  exact ⟨he.symm ▸ ha,by rw [he]; exact hb,h⟩

end Directed.Cost
