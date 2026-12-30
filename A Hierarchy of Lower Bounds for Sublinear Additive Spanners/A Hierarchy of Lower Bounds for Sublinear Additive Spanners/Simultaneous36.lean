import Accuracy36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
namespace Adaptive36
variable {V : Type} {G S : Graph V} {K R : ℕ}

theorem combine (T : Frame G S K) (hk : 2 ≤ K)
    (large : Affine G S 4 96 (24*4^K))
    (small : ∀ l, 4 ≤ l → l ≤ R →
        Affine G S (l*(l-3)) ((4*K+2)*(l+2)*1) (4*(l+2)*1*l^K)) :
    Range G.simple S.simple K R := by
  intro ε hp he hr
  by_cases h : 32 ≤ K ∧ (K:ℝ) ≤ ε
  · exact adaptive T h.1 hp he h.2
  have hl : ε ≤ K+68 := by
    by_cases b : 32 ≤ K
    · linarith only [show ε < K by exact lt_of_not_ge (fun e => h ⟨b,e⟩)]
    have a : (K:ℝ) < 32 := by exact_mod_cast lt_of_not_ge b
    linarith
  refine ⟨T.sub,?_⟩
  intro x y xy
  let d := G.simple.dist x y
  have w : Walk G.adj x y d := ((shortest_iff (G := G)).mpr ⟨xy,rfl⟩).1
  suffices ∃ e : ℕ, Near S x y (d+e) ∧
      (e:ℝ) ≤ ε*d + ((4*(K:ℝ)+6712)/ε)^(K-1) by
    obtain ⟨e,⟨_,p,l⟩,b⟩ := this
    obtain ⟨v,hv⟩ := toMathlib (G := S.simple) p
    refine ⟨⟨v⟩,?_⟩
    have z := (Nat.cast_le (α := ℝ)).mpr ((SimpleGraph.dist_le v).trans (hv.trans_le l))
    rw [Nat.cast_add] at z
    change _ ≤ (1+ε)*d + _
    linarith only [z,b]
  by_cases a : 24 ≤ ε
  · obtain ⟨e,p,g⟩ := large _ _ _ w
    have b : e ≤ 24*d+24*4^(K-1) := by
      have q : (4:ℕ)^K = 4^(K-1)*4 := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ K)]
      rw [q] at g
      omega
    have c : ε*(↑(4:ℕ):ℝ) ≤ 4*(K:ℝ)+272 := by norm_num;linarith
    have u := Wide36.absorb hk hp c
    have v : (e:ℝ) ≤ 24*d+24*(↑(4:ℕ):ℝ)^(K-1) := by exact_mod_cast b
    exact ⟨e,p,v.trans (add_le_add (mul_le_mul_of_nonneg_right a (by positivity)) u)⟩
  obtain ⟨l,r,s,t,u⟩ := Wide36.ceiling hk hp (by linarith) (hr.resolve_right a)
  obtain ⟨e,p,g⟩ := small l r s _ _ _ w
  exact ⟨e,p,Wide36.scaled hk hp r t u g⟩

theorem cappedRange (T : Cap G S K R 1 2) (hk : 2 ≤ K) :
    Range G.simple S.simple K R := by
  cases K with
  | zero => omega
  | succ k =>
    exact combine (capped T) hk (T.plateau (by decide) (by decide : 4 ≤ 4) T.lower (by omega))
      (fun _ hl hr => T.globalBound (by decide) hl hr (by omega))

theorem ordinaryRange (T : Layers G S K R 1 2) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    Range G.simple S.simple K R := by
  cases K with
  | zero => omega
  | succ k =>
    exact combine (ordinary T hr) hk (T.plateau (by decide) (by decide : 4 ≤ 4) hr (by omega))
      (fun _ hl h => T.globalBound (by decide) hl h (by omega))

end Adaptive36
