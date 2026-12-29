import LocalError.Light

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {N : Network V} {s t x : V} {H : Finset (Sym2 V)}

@[simp] theorem missing_reverse (p : N.G.Walk s t) : missing H p.reverse = missing H p := by
  simp [missing,List.filter_reverse]

theorem cut (p : N.G.Walk s t) (k : ℕ) (hk : k < missing H p) :
    ∃ (i : V) (l : N.G.Walk s i) (r : N.G.Walk i t), p = l.append r ∧
      missing H l = k ∧ ∃ j, N.G.Adj i j ∧ s(i,j) ∉ H ∧ s(i,j) ∈ p.edges := by
  induction k generalizing s with
  | zero =>
    obtain ⟨u,v,a,q,r,hp,ha,hm⟩ := split_missing p hk
    have he : missing H p = missing H q + (missing H r + 1) := by
      rw [hp,missing_append]
      simp [missing,ha]
    exact ⟨u,q,.cons a r,hp,by omega,v,a,ha,by simp [hp]⟩
  | succ k ih =>
    obtain ⟨u,v,a,q,r,hp,ha,hm⟩ := split_missing (H := H) p (by omega)
    obtain ⟨i,l,b,hr,hl,j,hj,he,hw⟩ := ih r (by omega)
    refine ⟨i,q.append (.cons a l),b,by simp [hp,hr,← Walk.append_assoc],?_,
      j,hj,he,by simp [hp,hw]⟩
    have hm' : missing H p = missing H (q.append (.cons a l)) + missing H b := by
      rw [hp,hr,← Walk.cons_append,Walk.append_assoc,missing_append]
    rw [hr,missing_append] at hm
    omega

end LocalError.Network
