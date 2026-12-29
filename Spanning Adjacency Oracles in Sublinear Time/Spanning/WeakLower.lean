import Spanning.WeakScale
import Spanning.BoardCount
import Spanning.BoardRow

namespace Spanning.Lower.Exposure
open Finset
variable {n b s h : ℕ}

theorem make_layout (bp : 0 < b) (hp : 0 < h) (sp : 0 < s)
    (fits : b*(4*h*s) ≤ n) : Nonempty (Layout n b (Fin (2*h)) s) := by
  let V := Fin (2*h)
  let A := Fin b × V × Bool × Fin s
  have space : Fintype.card A ≤ Fintype.card (Vertex n) := by
    simp only [A,V,Vertex,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    linarith
  obtain ⟨L⟩ := Function.Embedding.nonempty_of_card_le space
  let _ : Nonempty A := ⟨(⟨0,bp⟩,⟨0,by omega⟩,false,⟨0,sp⟩)⟩
  let f := Function.invFun L
  let r : PortPair V s ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans
    ⟨Fin.val,Fin.val_injective⟩
  refine ⟨⟨L,fun x => ((f x).1,(f x).2.1),?_,r⟩⟩
  intro j v t i
  have e : f (L (j,v,t,i)) = (j,v,t,i) := Function.leftInverse_invFun L.injective _
  simp only [e]

theorem fit_count {p C : ℕ} (hp : 4 ≤ h) (big : 96*C+1 ≤ s)
    (large : 4*h*s ≤ n) (blocks : b = n/(4*h*s))
    (count : b*(2*h*(s*s)) ≤ 12*(C*n)+6*p*(2*h*(s*s))) :
    n ≤ 96*h*s*p := by
  have sp : 0 < s := by omega
  have up : 0 < 4*h*s := Nat.mul_pos (by omega) sp
  have e : n < (b+1)*(4*h*s) := by
    by_contra! g
    have := (Nat.le_div_iff_mul_le up).mpr g
    omega
  have g : n ≤ 2*b*(4*h*s) := by
    have : 1 ≤ b := by rw [blocks];exact (Nat.le_div_iff_mul_le up).mpr (by simpa using large)
    exact e.le.trans (Nat.mul_le_mul_right _ (by omega))
  have f : 12*(C*n) ≤ b*h*(s*s) := by
    have z := Nat.mul_le_mul_left (b*h*s) (show 96*C ≤ s by omega)
    linarith [Nat.mul_le_mul_left (12*C) g]
  have l : b ≤ 12*p := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < h*(s*s) from
      Nat.mul_pos (by omega) (Nat.mul_pos sp sp))
    linarith
  linarith [Nat.mul_le_mul_right (4*h*s) l]

end Spanning.Lower.Exposure

namespace Spanning.Lower.Exposure
open Finset
variable {n p q C h s u : ℕ}

theorem ordinary_exists (hp : 4 ≤ h) (sp : 0 < s) (odd : h*(s*s) = 2*u+1) :
    (pool (Fin (2*h)) s).Nonempty := by
  let a : PortPair (Fin (2*h)) s := (⟨0,by omega⟩,⟨0,sp⟩,⟨0,sp⟩)
  let r : PortPair (Fin (2*h)) s := (⟨1,by omega⟩,⟨0,sp⟩,⟨0,sp⟩)
  have diff : a.1 ≠ r.1 := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have live := law_live (Fintype.card_fin (2*h)) (by omega) odd diff false
  rw [← slice (Fintype.card_fin (2*h))] at live
  obtain ⟨w,m⟩ := live
  exact ⟨w,(mem_filter.mp m).1⟩

theorem finite_weak (P : Scheme n p q)
    (ok : ∀ I : Input n, 2*P.coins.card ≤ 3*(wins P I (C*n) false).card)
    (big : s = 96*C+1) (large : 4*height s q*s ≤ n) : n ≤ 96*height s q*s*p := by
  let h := height s q
  obtain ⟨hp,size⟩ := height_lower s q
  have sp : 0 < s := by omega
  have up : 0 < 4*h*s := Nat.mul_pos (by unfold h;omega) sp
  let b := n/(4*h*s)
  have bp : 0 < b := (Nat.le_div_iff_mul_le up).mpr (by simpa [h] using large)
  obtain ⟨L⟩ := make_layout bp (show 0 < h by unfold h;omega) sp (Nat.div_mul_le_self n _)
  obtain ⟨u,odd⟩ := height_odd s q ⟨48*C,by omega⟩
  have c := (L.blocks h).finite_count P (Fintype.card_fin (2*h)) hp odd
    (ordinary_exists hp sp odd) size ok
  apply fit_count (b := b) (C := C) hp big.ge large rfl
  simpa only [PortPair,Fintype.card_prod,Fintype.card_fin] using c

end Spanning.Lower.Exposure

namespace Spanning.Lower
open Exposure

/-- The weak-model lower bound with the exact quantifiers of Target31. -/
theorem theorem_3_1 (p q : ℕ → ℕ) (family : WeakFamily p q) (r : ℕ) (rp : 0 < r) :
    ∃ C N : ℕ, ∀ n ≥ N, n^(r-1) ≤ C*(p n)^r := by
  obtain ⟨C,d,N,ok⟩ := family
  let s := 96*C+1
  obtain ⟨M,all⟩ := scale (q := q) (C := C) (d := d) (N := N)
    (fun n h => (ok n h).1) s r
  refine ⟨1,M,fun n hn => ?_⟩
  obtain ⟨hn',pos,small⟩ := all n hn
  obtain ⟨P,win⟩ := (ok n hn').2
  have D : 0 < 96*height s (q n)*s :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by have := (height_lower s (q n)).1;omega))
      (by unfold s;omega)
  have e : 96*height s (q n)*s ≤ n := by
    apply le_trans _ small
    simpa only [pow_one] using Nat.pow_le_pow_right D (show 1 ≤ r from rp)
  have large : 4*height s (q n)*s ≤ n := by linarith [Nat.zero_le (height s (q n)*s)]
  exact exponent pos rp small (finite_weak P win rfl large)

/-- A reciprocal exponent covers every fixed positive gap in the upper
exponent. Use the lower estimate at half that gap to exclude big O. -/
theorem no_sublinear (p q : ℕ → ℕ) (family : WeakFamily p q) (r : ℕ) (rp : 0 < r) :
    ¬ ∃ D M : ℕ, ∀ n ≥ M, (p n)^r ≤ D*n^(r-1) := by
  rintro ⟨D,M,t⟩
  obtain ⟨C,N,f⟩ := theorem_3_1 p q family (2*r) (by omega)
  let n := N+M+C*D^2+1
  have a : n^(2*r-1) ≤ C*(p n)^(2*r) := f n (by unfold n;omega)
  have b := Nat.pow_le_pow_left (t n (by unfold n;omega)) 2
  rw [mul_pow,← pow_mul,← pow_mul] at b
  rw [mul_comm 2 r] at a
  have z := a.trans (Nat.mul_le_mul_left C b)
  have w : n ≤ C*D^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n^((r-1)*2) from Nat.pow_pos (by unfold n;omega))
    rw [show r*2-1 = (r-1)*2+1 by omega,pow_succ'] at z
    rwa [mul_assoc C]
  unfold n at w
  omega

end Spanning.Lower
