import CapProfile
set_option autoImplicit false
namespace Hierarchy.Upper
open FullBlock
variable {V : Type} {G S : Graph V} {K R d e : ℕ}

/-- For large depth the plateau at four suffices even for the sharp tail. -/
theorem settle4 (hr : 4 ≤ R) (hk : 8*R ≤ K) (h : e ≤ 24*d+6*4^K) :
    R*e ≤ 4*K*d + fee K R d := by
  have w : 4^K ≤ width R K := by
    unfold width
    conv_lhs => rw [show K = 2 + (K-2) by omega,pow_add]
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) _)
  unfold fee
  split
  · rename_i large
    have v : 4^K ≤ d := by
      have a : 4*width R K ≤ K*width R K*(R*(R+6)+2) :=
        (Nat.mul_le_mul_right _ (show 4 ≤ K by omega)).trans (Nat.le_mul_of_pos_right _ (by positivity))
      omega
    linarith only [Nat.mul_le_mul_left R (show e ≤ 30*d by omega),
      Nat.mul_le_mul_right d (show 30*R ≤ 4*K by omega)]
  linarith only [Nat.mul_le_mul_left R h,Nat.mul_le_mul_right d (show 24*R ≤ 4*K by omega),
    Nat.mul_le_mul (show 6*R ≤ 4*K by omega) w]

theorem Cap.longGuarantee (T : Cap G S K R 1 2) (big : 8*R ≤ K) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    LongGuarantee G.simple S.simple K R := by
  have h := T.sharp hk hr
  have bill (x y) (q : G.simple.Reachable x y) :
      R*(S.simple.dist x y - G.simple.dist x y) ≤
        4*K*G.simple.dist x y + fee K R (G.simple.dist x y) := by
    cases K with
    | zero => omega
    | succ k =>
      have w := ((shortest_iff (G := G)).mpr ⟨q,rfl⟩).1
      obtain ⟨e,⟨_,p,l⟩,c⟩ := T.plateau (by decide) (by decide : 4 ≤ 4) hr (by omega) x y _ w
      obtain ⟨v,hv⟩ := toMathlib (G := S.simple) p
      have a := (SimpleGraph.dist_le v).trans (hv.trans_le l)
      apply settle4 hr big
      omega
  refine ⟨h,⟨h.original.1,?_⟩,bill,?_⟩
  · intro x y q
    refine ⟨(h.original.2 x y q).1,?_⟩
    let d := G.simple.dist x y
    unfold FullBlock.bound
    by_cases small : d ≤ R^K
    · rw [ite_eq_left small,sharpTarget,ite_eq_left small]
      exact h.power x y q small
    rw [ite_eq_right small]
    have u : (S.simple.dist x y:ℝ) ≤ d + ((S.simple.dist x y-d:ℕ):ℝ) := by
      exact_mod_cast (show S.simple.dist x y ≤ d+(S.simple.dist x y-d) by omega)
    exact u.trans (add_le_add_right (as_real hr (by omega : 0 < d) (bill x y q)) _)
  · intro x y q hd
    simpa [fee,hd] using bill x y q
end Hierarchy.Upper

open Hierarchy Hierarchy.Upper
noncomputable section
namespace Wide36
variable {K R M l d e : ℕ} {ε : ℝ}
variable {V : Type} {G S : Graph V} {x y : V}

/-- For large epsilon the scale-four plateau gives 24d+6·4^K on all walks. -/
theorem capWalk (T : Cap G S K M 1 2) (hk : 2 ≤ K) (hm : 4 ≤ M)
    (hp : 0 < ε) (he : ε ≤ K)
    (hr : (4*(K:ℝ)+242)/ε ≤ M ∨ 24 ≤ ε)
    (w : Walk G.adj x y d) :
    ∃ e : ℕ, Near S x y (d+e) ∧ (e:ℝ) ≤ ε*d + ((4*(K:ℝ)+6712)/ε)^(K-1) := by
  cases K with
  | zero => omega
  | succ k =>
    by_cases h : 24 ≤ ε
    · obtain ⟨e,p,g⟩ := T.plateau (by decide) (by decide : 4 ≤ 4) hm (by omega) x y d w
      have b : e ≤ 24*d+24*4^k := by
        rw [pow_succ] at g
        omega
      have c : ε*(↑(4:ℕ):ℝ) ≤ 4*((↑(k+1:ℕ)):ℝ)+272 := by norm_num;push_cast at he;linarith
      have u := absorb hk hp c
      have v : (e:ℝ) ≤ 24*d+24*(↑(4:ℕ):ℝ)^k := by exact_mod_cast b
      exact ⟨e,p,v.trans (add_le_add (mul_le_mul_of_nonneg_right h (by positivity)) u)⟩
    obtain ⟨l,hl,hu,limit,slope⟩ := ceiling hk hp (by linarith) (hr.resolve_right h)
    obtain ⟨e,p,g⟩ := T.globalBound (by decide) hl hu (by omega) x y d w
    exact ⟨e,p,scaled hk hp hl limit slope g⟩
theorem capGraph {U W : Graph V} (T : Cap U W K M 1 2) (hk : 2 ≤ K) (hm : 4 ≤ M) :
    Range U.simple W.simple K M := by
  intro ε hp he hr
  refine ⟨T.sub,?_⟩
  intro x y xy
  have w := ((shortest_iff (G := U)).mpr ⟨xy,rfl⟩).1
  obtain ⟨e,⟨_,p,l⟩,b⟩ := capWalk T hk hm hp he hr w
  obtain ⟨v,hv⟩ := toMathlib (G := W.simple) p
  have d := (SimpleGraph.dist_le v).trans (hv.trans_le l)
  refine ⟨⟨v⟩,?_⟩
  have z := (Nat.cast_le (α := ℝ)).mpr d
  rw [Nat.cast_add] at z
  linarith only [z,b]

end Wide36
end
