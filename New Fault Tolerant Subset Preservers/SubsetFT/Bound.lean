import SubsetFT.Dag

namespace SubsetFT
variable {n : Nat} {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {G : Rel n} {w : Cost n A}

theorem parameters {s d : Nat} (hd : 0 < d) (hs : s ≤ n) (hk : 0 < s/d) :
    n ≤ s/d*(n/(s/d)+1) ∧ s*(n/(s/d)+1) ≤ 4*d*n := by
  let k := s/d
  have hk' : 0 < k := hk
  have a : d*k ≤ s := Nat.mul_div_le s d
  have b : k ≤ n := Nat.le_trans (Nat.div_le_self s d) hs
  have e := Nat.div_add_mod n k
  have r := Nat.mod_lt n hk'
  have lo : n ≤ k*(n/k+1) := by rw [Nat.mul_succ]; omega
  have hi : k*(n/k+1) ≤ 2*n := by rw [Nat.mul_succ]; omega
  have small : s ≤ 2*d*k := by
    have u : d*k+s%d = s := Nat.div_add_mod s d
    have v := Nat.mod_lt s hd
    have j : d ≤ d*k := by simpa using Nat.mul_le_mul_left d (show 1 ≤ k from hk')
    rw [Nat.mul_assoc]; omega
  refine ⟨lo,Nat.le_trans (Nat.mul_le_mul_right (n/k+1) small) ?_⟩
  rw [Nat.mul_assoc (2*d)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hi)
  rw [← Nat.mul_assoc, Nat.mul_right_comm 2 d 2]
  exact Nat.le_refl _

theorem budget {u s L d : Nat} (h : u ≤ 2*s) (hl : s*L ≤ 4*d*n) (hd : 0 < d) :
    u*u*(4*L) + u*(2*n) ≤ 68*n*s*d := by
  have first := Nat.mul_le_mul_right (4*L) (Nat.mul_le_mul h h)
  rw [Nat.mul_mul_mul_comm 2 s 2 s, Nat.mul_mul_mul_comm (2*2) (s*s) 4 L,
      Nat.mul_assoc s s L] at first
  have aux := Nat.mul_le_mul_left s hl
  rw [Nat.mul_left_comm s (4*d) n, Nat.mul_assoc 4 d, Nat.mul_comm s n,
    Nat.mul_comm d (n*s)] at aux
  have second := Nat.mul_le_mul_right (2*n) h
  rw [Nat.mul_mul_mul_comm 2 s 2 n,Nat.mul_comm s n] at second
  have extra : n*s ≤ n*s*d := by simpa using Nat.mul_le_mul_left (n*s) (show 1 ≤ d from hd)
  rw [Nat.mul_assoc 68 n s,Nat.mul_assoc 68 (n*s) d]
  omega

theorem choose_split (pos : Positive G (refineCost w)) (S : Hit.V n)
    (hs : S.length ≤ n) :
    ∃ L U, S ⊆ U ∧ Splits G w L U ∧ U.length ≤ 2*S.length ∧
      S.length*L ≤ 4*depth n*n := by
  have hd : 0 < depth n := Nat.succ_pos _
  by_cases h : 0 < S.length/depth n
  · obtain ⟨b,lim⟩ := parameters hd hs h
    have hn : 0 < n := by
      have := Nat.div_le_self S.length (depth n); omega
    obtain ⟨R,len,hit⟩ := landmarks pos hn b
    refine ⟨_,S ++ R,fun _ e => List.mem_append_left _ e,?_,?_,lim⟩
    · intro a b f c h' l
      obtain ⟨x,hx,k⟩ := hit h' l
      exact ⟨x,List.mem_append_right _ hx,k⟩
    · have := Nat.mul_div_le S.length (depth n)
      rw [List.length_append]; omega
  · refine ⟨n,S,fun _ e => e,?_,by omega,?_⟩
    · intro s t f a best long
      rcases interior (fun _ _ e => pos e.1) best with ⟨_,eq⟩|⟨st,D,nd,len,inside⟩
      · subst a; exact False.elim (Nat.not_lt_zero n long)
      have clean : (s::D).Nodup := List.nodup_cons.mpr
        ⟨fun k => (inside s k).1 rfl,nd⟩
      have count := clean.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
      rw [List.length_cons,List.length_finRange] at count
      omega
    · have e := Nat.div_add_mod S.length (depth n)
      rw [Nat.eq_zero_of_not_pos h,Nat.mul_zero] at e
      have := Nat.mod_lt S.length hd
      exact Nat.mul_le_mul_right n (by omega)

/-- Theorem 33 and the general weighted upper bound of Theorem 6.
depth n = floor(log₂(n²(2n²+n+1))) + 1 for positive n.
Every finite DAG is represented in topological vertex order. -/
theorem theorem33 (nn : Nonnegative G w) (ord : Forward G) (S : Hit.V n) (nd : S.Nodup) :
    ∃ H, AtMost true H (68*n*S.length*depth n) ∧
      Preserves G H w (productPairs S S) (General true) := by
  have count := nd.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at count
  obtain ⟨L,U,sub,split,small,lim⟩ := choose_split (w := w) (G := G) (fun _ _ e h => Nat.not_succ_le_zero 0 (h.2 (nn e))) S count
  obtain ⟨H,⟨D,cov,len⟩,pr⟩ := dag_given_split nn ord split
  exact ⟨H,⟨D,cov,Nat.le_trans len (budget small lim (Nat.succ_pos _))⟩,
    pr.1,fun f hf s t pair => pr.2 f hf s t ⟨sub pair.1,sub pair.2⟩⟩
end SubsetFT
