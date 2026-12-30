import Exact35
import Uniform36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
open scoped Classical
namespace Endpoints35
variable {V : Type} [Fintype V] {K R : ℕ}

/-- Both the original cutoff and the trimmed cutoff suffice for the
zero-margin induction. No use of the large-scale constant at l = 2,3. -/
theorem cutoff_min {l R : ℕ} (hl : 2 ≤ l) (hr : l ≤ R) (h4 : 4 ≤ R) (i : ℕ) :
    l^(i+1)+2*incomplete l 1 0 i ≤ min ((R+2)^(i+1)) (4*R^(i+1)) := by
  apply le_min
  · exact (cutoff hl (by decide : 0 < 1) 0 i).trans
      (Nat.pow_le_pow_left (by omega) (i+1))
  have a : incomplete l 1 0 i ≤ incomplete l 1 2 i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [incomplete,incomplete]
      have h : margin 0 (i+1) = 0 := by simp [margin]
      omega
  have b := capBound hr h4 (by decide : 0 < 1) (by decide : 2 = 2*1) i
  rw [Nat.mul_one] at b
  omega

/-- Lemmas 3.4 and 3.5 for the actual level-one purchase and higher
joins of stitch. The first level is strict even though the generic
higher-level interface permits two units of slack there. -/
theorem local_purchase (G : Graph V) (s : History V) (hk : 2 ≤ K) (hr : 4 ≤ R)
    (U : ℕ → ℕ) (ok : ∀ j, 2 ≤ j → j ≤ K → min ((R+2)^j) (4*R^j) ≤ U j) :
    let A := centers s K
    ∃ D : Edges V,
      D.card ≤ Zero31.invoice G K U s + Zero31.supplement G (pool s 1) (pool s 2) ∧
      Zero31.Covers G (pool s 1) (pool s 2) D ∧
      ∀ l, 2 ≤ l → l ≤ R → ∀ i ≤ K, Local G (subgraph G D) (A (i+1))
        (l^i) (complete l 1 0 i) (incomplete l 1 0 i) := by
  intro A
  obtain ⟨D,c,t,b,f,j⟩ := Zero31.stitch G s hk U
  refine ⟨D,c,t,?_⟩
  intro l hl hR i hi
  induction i with
  | zero => simpa [A,complete,incomplete] using b
  | succ i ih =>
    intro x y n w hn
    let L := if i = 0 then l+2 else U (i+1)
    have bridge : Join G (subgraph G D) (A (i+1)) (A (i+1+1)) L
        (extra 1 (i+1)) (margin 0 (i+1)) := by
      cases i with
      | zero =>
        simpa [A,centers,extra,margin,show 1 ≤ K by omega,hk] using t.join L
      | succ i =>
        simpa [A,L,extra,margin] using j (i+1+1) (by omega) hi
    have cut : n+2*incomplete l 1 0 i ≤ L := by
      by_cases e : i = 0
      · subst i
        simpa [L,incomplete] using hn
      rw [show L = U (i+1) by simp [L,e]]
      exact (Nat.add_le_add_right hn _).trans ((cutoff_min hl hR hr i).trans (ok _ (by omega) hi))
    rw [complete,incomplete]
    rw [pow_succ'] at hn
    rcases intervals (ih (by omega)) l w hn with a|a
    · exact Or.inl (a.weaken (by omega))
    rw [← pow_succ'] at hn
    rcases resolve (G := G) (S := subgraph G D) (fun _ _ e => e.1) (f (i+1+1) (by omega) (by omega)) bridge a cut with p|⟨u,v⟩
    · exact Or.inl (p.weaken (by omega))
    · exact Or.inr ⟨u.more (by omega),v.more (by omega)⟩
end Endpoints35
