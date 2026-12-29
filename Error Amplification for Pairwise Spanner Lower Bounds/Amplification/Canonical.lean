import Amplification.Product
open SimpleGraph Finset
namespace Amplification.Product
noncomputable section
variable {V : Type*} {k : ℕ} {T : Finset V} {G : SimpleGraph V}

def mix (u v : Fin k → T) (n : ℕ) (j : Fin k) := if j.val < n then v j else u j

lemma ends (u v : Fin k → T) (i : Fin k) :
    let d : Fin (k*k) := ⟨i.val*k, Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt i.isLt)⟩
    lift u v i (vec u i) = port d (mix u v i.val) ∧
    lift u v i (vec v i) = port d (mix u v (i.val+1)) := by
  dsimp only [lift]
  constructor <;> refine node_ext rfl ?_ <;> intro j <;> by_cases hj : j = i
  · subst j; rw [copy_x]; simp [lay,port,mix,vec]
  · rw [copy_off _ _ _ _ hj]
    simp only [lay,port,mix,vec,context,Fin.lt_def]
  · subst j; rw [copy_x]; simp [lay,port,mix,vec]
  · rw [copy_off _ _ _ _ hj]
    have he : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp only [lay,port,mix,vec,context,Fin.lt_def,he]

lemma within_layer {u v : Fin k → T} (i : Fin k) (hr : G.Reachable (vec u i) (vec v i)) :
    let d : Fin (k*k) := ⟨i.val*k, Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt i.isLt)⟩
    ∃ w : (graph G T k).Walk (port d (mix u v i.val)) (port d (mix u v (i.val+1))),
      w.length = G.dist (vec u i) (vec v i) := by
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  let f : G →g (graph G T k) := ⟨lift u v i, fun e => copy_adj i _ e⟩
  dsimp only
  rw [← (ends u v i).1, ← (ends u v i).2]
  exact ⟨p.map f, by rw [Walk.length_map,hp]⟩

theorem canonical (hk : 0 < k) (u v : Fin k → T)
    (hr : ∀ i, G.Reachable (vec u i) (vec v i)) :
    ∃ w : (graph G T k).Walk (first hk u) (last hk v),
      w.length = (k-1)*k + (lay T k).cost G (first hk u) (last hk v) := by
  let f (i : Fin k) := G.dist (vec u i) (vec v i)
  have aux (n : ℕ) (hn : n ≤ k) :
      ∃ w : (graph G T k).Walk (first hk u)
        (port ⟨(n-1)*k,Nat.mul_lt_mul_of_pos_right (by omega) hk⟩ (mix u v n)),
        w.length = (n-1)*k + ∑ j, if j.val < n then f j else 0 := by
    induction n with
    | zero =>
      have hm : mix u v 0 = u := by funext j; simp [mix]
      rw [hm,show port (k:=k) ⟨(0-1)*k,by simp [hk]⟩ u = first hk u from node_ext (by simp [lay,port,first]) (fun _ => rfl)]
      exact ⟨.nil,by simp⟩
    | succ n ih =>
      let i : Fin k := ⟨n,hn⟩
      have h₁ := Nat.mul_lt_mul_of_pos_right (show n-1 < k by omega) hk
      have h₂ := Nat.mul_lt_mul_of_pos_right (show n < k from hn) hk
      have le := Nat.mul_le_mul_right k (Nat.sub_le n 1)
      obtain ⟨p,hp⟩ := ih (by omega)
      have bridge : ∃ w : (graph G T k).Walk (port ⟨(n-1)*k,h₁⟩ (mix u v n))
          (port ⟨n*k,h₂⟩ (mix u v n)), w.length = n*k - (n-1)*k := by
        have w := walk_port G (mix u v n) ((n-1)*k) (n*k-(n-1)*k) h₁ (by omega)
        have eq : (⟨(n-1)*k+(n*k-(n-1)*k),by omega⟩ : Fin (k*k)) = ⟨n*k,h₂⟩ := Fin.ext (by dsimp; omega)
        rw [eq] at w
        exact w
      obtain ⟨q,hq⟩ := bridge
      obtain ⟨r,hr'⟩ := within_layer i (hr i)
      have split (j : Fin k) : (if j.val < n+1 then f j else 0) =
          (if j.val < n then f j else 0) + (if j = i then f i else 0) := by
        by_cases h : j = i
        · subst j; simp [i]
        · have he : j.val < n+1 ↔ j.val < n := by have : j.val ≠ n := fun e => h (Fin.ext e); omega
          simp [h,he]
      refine ⟨(p.append q).append r,?_⟩
      simp only [Walk.length_append,hp,hq,hr',split,sum_add_distrib,
        sum_ite_eq',mem_univ,ite_true,Nat.add_sub_cancel]
      change _ + f i = _
      omega
  have hm : mix u v k = v := by funext j; simp [mix]
  have a := aux k le_rfl
  rw [hm] at a
  simp only [Fin.is_lt, ite_true] at a
  exact a

theorem exact_distance (hk : 0 < k) (u v : Fin k → T)
    (hr : ∀ i, G.Reachable (vec u i) (vec v i)) :
    (graph G T k).dist (first hk u) (last hk v) =
      (k-1)*k + (lay T k).cost G (first hk u) (last hk v) := by
  obtain ⟨p,hp⟩ := canonical hk u v hr
  refine le_antisymm ((dist_le p).trans_eq hp) ?_
  obtain ⟨w,hw⟩ := p.reachable.exists_walk_length_eq_dist
  obtain ⟨f,hf,hb,_⟩ := Layout.trace (fun _ _ e => step e) w
  have lo : (lay T k).cost G (first hk u) (last hk v) ≤ ∑ i, f i := by
    apply sum_le_sum
    intro i _
    obtain ⟨q,hq⟩ := hf i
    exact (dist_le q).trans_eq hq
  rw [← hw]
  change (k-1)*k + ∑ i, f i ≤ 0 + w.length at hb
  omega

end
end Amplification.Product
