import Ledger.Build
namespace VeryFaulty.Unit.AB
open Identify Comb Finset Sum
variable {d g : ℕ} (hd : 0 < d)
noncomputable abbrev bot := next 0 trivialTree hd
abbrev W := Node d (3*d) (bot hd)
noncomputable def tree2 := graph (3*d) (bot hd) d
noncomputable def pin (i j : Fin d) : W hd := sub (3*d) (bot hd) i (leaf j)
noncomputable def top : W hd := start (3*d) (bot hd) ⟨0,hd⟩
noncomputable def fail2 (i j : Fin d) := faults (3*d) (bot hd) i (cut j)
noncomputable def depth : W hd → ℕ := level (3*d) (bot hd) height
def stem (i : Fin d) := i.val + gap (3*d) i

theorem slope2 : Feasible (tree2 hd) one (depth hd) := by
  rintro (⟨i,a⟩|⟨i,x⟩) (⟨j,b⟩|⟨j,y⟩) he <;>
    rw [tree2,mem] at he <;> simp only [Arc,depth,level,one] at he ⊢
  · rcases he with ⟨_,_,_⟩|⟨rfl,_⟩ <;> omega
  · obtain ⟨rfl,rfl,rfl⟩ := he
    have := gapPos (3*d) j
    simp only [last,show height (bot hd).root = 0 by rfl]; omega
  · obtain ⟨rfl,he⟩ := he
    exact (show height y ≤ height x+1 ∧ height x ≤ height y+1 from slope he).imp
      (fun h => by omega) (fun h => by omega)

theorem cut2 (i j : Fin d) : fail2 hd i j ⊆ tree2 hd ∧ (fail2 hd i j).card ≤ 2 := by
  classical
  exact ⟨filter_subset _ _,(fault_count _ _ _ _).trans (Nat.add_le_add_right (cut_spec _).2 1)⟩

theorem simple2 : Clean (tree2 hd) := clean _ _ (clean _ _ baseGood.simple)

theorem detached (i j a b : Fin d) : (pin hd i j,pin hd a b) ∉ tree2 hd := by
  intro e
  rw [tree2,mem] at e
  have f : (leaf j,leaf b) ∈ tree d := e.2
  rw [tree,mem] at f
  exact notMem_empty _ f.2

theorem size2 : Fintype.card (W hd) ≤ 10*d^3 := by
  have e : 2*Fintype.card (W hd) =
      d*((d+1)*(3*d+3))+d*(2*Fintype.card (Vertex d)) := size_next hd (3*d) (bot hd)
  rw [Identify.size hd] at e
  nlinarith [Nat.le_pow (a := d) (by decide : 0 < 2),Nat.pow_le_pow_right hd (by decide : 2 ≤ 3)]

variable {J : Type} (z : J ↪ Fin d × Fin d)

theorem double (short : ∀ x, radius (z x).2 + g ≤ 3*d)
    (apart : ∀ x y, x ≠ y → (z x).1 = (z y).1 →
      radius (z x).2 + g ≤ radius (z y).2 ∨ radius (z y).2 + g ≤ radius (z x).2)
    (x : J) :
    Selected (tree2 hd \ fail2 hd (z x).1 (z x).2) (top hd)
      (fun j => pin hd (z j).1 (z j).2) x (stem (z x).1 + radius (z x).2) g := by
  let i := (z x).1
  let j := (z x).2
  let φ := potentialAt (3*d) (bot hd) i (after j g)
  have hf : Feasible (tree2 hd \ fail2 hd i j) one φ :=
    feasible _ _ _ _ _ (stable j g) (by change after j g (root hd) = 0; simp [root,after,start,Fin.le_def])
  have h0 : φ (top hd) = 0 := by simp [φ,top,potentialAt,start,base,Fin.le_def]
  have exactD (a b) : depth hd (pin hd a b) = stem a + radius b := rfl
  refine ⟨reach (3*d) (bot hd) i (cut j) (leaf j) _ (radial hd j).1,?_,?_,?_⟩
  · intro a p
    have e := potential hf p
    change φ (pin hd i j) ≤ φ (top hd)+a at e
    rw [h0] at e
    simpa [φ,pin,potentialAt,sub,base,leaf,after,stem,i,j] using e
  · intro y ne a p
    have e := potential hf p
    rw [h0,zero_add] at e
    apply le_trans _ e
    have sm := short x
    change stem i + radius j + g ≤ φ (pin hd (z y).1 (z y).2)
    change radius j + g ≤ 3*d at sm
    simp only [φ,pin,sub,potentialAt,base]
    rcases lt_trichotomy (z y).1 i with lt|eq|gt
    · have := earlier (B := 3*d) lt
      rw [ite_eq_left lt.le,ite_eq_right lt.ne]; unfold stem; omega
    · rw [eq,ite_eq_left le_rfl,ite_eq_left rfl]
      have hh := apart x y (Ne.symm ne) eq.symm
      change radius j + g ≤ radius (z y).2 ∨ radius (z y).2 + g ≤ radius j at hh
      have diff : (z y).2 ≠ j := fun e => ne (z.injective (Prod.ext eq e))
      simp only [leaf,sub,after,stem]
      unfold radius gap at hh ⊢
      split <;> omega
    · have w := branch (3*d) i
      have l : 3*d+3 ≤ gap (3*d) (z y).1 := by
        simpa only [one_mul,gap] using Nat.mul_le_mul_right (3*d+3)
          (by omega : 1 ≤ d-(z y).1.val)
      rw [ite_eq_right gt.not_ge,ite_eq_right gt.ne']; unfold stem; omega
  · intro u v ne a p
    have h := p.mono (show tree2 hd \ fail2 hd i j ⊆ tree2 hd from sdiff_subset)
    have m := potential (slope2 hd) h
    have n := potential (slope2 hd) h.reverse
    simp only [exactD,stem] at m n
    rcases lt_trichotomy (z u).1 (z v).1 with lt|eq|gt
    · have := earlier (B := 3*d) lt; have := short v; omega
    · have := apart u v ne eq; rw [eq] at m n; omega
    · have := earlier (B := 3*d) gt; have := short u; omega
end VeryFaulty.Unit.AB
