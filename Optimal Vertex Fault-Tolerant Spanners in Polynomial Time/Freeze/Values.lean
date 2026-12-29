import Freeze.Stream
noncomputable section
namespace PolynomialVFT.Freeze.Stars
open SimpleGraph Finset VFTSpanners
attribute [local instance] Classical.propDecidable
variable {r : ℕ} {A h : ℝ}

def value (A h : ℝ) (i : Fin r) := 2*h + total A i

theorem route (a : Scale r A h) (i x y : Fin r) :
    Exact (cost A h) (stage (i.val+1)) (leaf false x) (leaf true y) (value A h i) := by
  let G : SimpleGraph (V r) := edgeGraph (stage (i.val+1))
  have edge {u v : V r} (he : s(u,v) ∈ stage (i.val+1)) : G.Adj u v :=
    (mem_edgeSet _).mp ((mem_edgeGraph _ _).mpr ⟨he,nodiag he⟩)
  have es (s : Bool) (p : P r) : G.Adj (hub s) (endpt s p) :=
    edge (mem.mpr (.inl ⟨s,p,rfl⟩))
  have ec : G.Adj (arm false i) (arm true i) :=
    edge (mem.mpr (.inr ⟨i,by omega,rfl⟩))
  constructor
  · let p : G.Walk (leaf false x) (leaf true y) :=
      .cons (es false (.inr x)).symm <| .cons (es false (.inl i)) <|
      .cons ec <| .cons (es true (.inl i)).symm <| .cons (es true (.inr y)) .nil
    refine ⟨p,?_⟩
    change walkWeight (cost A h) (G:=G) (u:=leaf false x) (v:=leaf true y) p = _
    dsimp only [p,leaf,arm]
    simp only [walkWeight_cons]
    change h + (stem A h (.inl i) + (cost A h (bridge i) +
      (stem A h (.inl i) + (h+0)))) = _
    rw [cross]
    unfold stem value total wire
    ring
  intro p
  have H : Bounds A h (stage (i.val+1)) (potential A h i false) := by
    intro u v huv
    rcases mem.mp huv with ⟨s,q,he⟩ | ⟨j,hj,he⟩
    · exact orient he (rays a i false s q)
    exact orient he (wires a i j false (by omega) (by simp))
  have hh := bound H p
  simp [leaf,endpt,potential,offset] at hh
  exact le_trans (by unfold value; apply le_of_eq; ring) hh

def table (r : ℕ) (A h : ℝ) (j : ℕ) :=
  run (test (cost A h) 3) (stream r A h j)

theorem exactTable (a : Scale r A h) (i x y : Fin r) :
    Exact (cost A h) (table r A h (i.val+1)) (leaf false x) (leaf true y) (value A h i) := by
  rw [table,(trajectory a _ i.isLt).2.2]
  exact route a i x y

theorem delta (a : Scale r A h) (i : Fin (r-1)) (x y : Fin r) :
    ∃ d, Exact (cost A h) (table r A h (i.val+1)) (leaf false x) (leaf true y) d ∧
      Exact (cost A h) (table r A h (i.val+2)) (leaf false x) (leaf true y) (d-1) := by
  let j : Fin r := ⟨i.val,by omega⟩
  let l : Fin r := ⟨i.val+1,by omega⟩
  refine ⟨_,exactTable a j x y,?_⟩
  have hh : value A h j - 1 = value A h l := by
    simp only [j,l,value,total,Nat.cast_add,Nat.cast_one]
    ring
  rw [hh]
  exact exactTable a l x y

end PolynomialVFT.Freeze.Stars
