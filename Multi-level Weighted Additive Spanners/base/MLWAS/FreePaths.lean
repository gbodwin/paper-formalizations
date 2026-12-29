import MLWAS.FreeMoves
namespace MLWAS.Continuous.Probe
open Finset
noncomputable section
open scoped Classical
open Pack
open Repair (hubBits)
variable {V : Type} [Fintype V] {G : Continuous.Graph V} {K H F : Edges V}
  {x y z : V} {e : Sym2 V} {d i : ℝ} {S : Finset V} {D : Trip G} {T : Finset (Trip G)}
  {q : ℕ}
variable {p : Move V} {J : Groups V}

theorem arm (sub : H ⊆ G.E) (u : K ⊆ G.E) (r : Walk G (H ∪ K) x z i)
    (p : Move V) (h : K.card ≤ 2*scale p.1.2) (a : x ∈ p.2) (v : z ∈ p.1.1) :
    Within G (H ∪ add G H p) x z i := by
  have live : Within G G.E x z i := ⟨_,le_rfl,r.mono (union_subset sub u)⟩
  refine route sub subset_union_left subset_union_right a
    (mem_filter.mpr ⟨mem_univ _,v⟩) live ?_
  exact ((patch_best H live).2.2 K u ⟨_,le_rfl,r⟩).trans h

theorem many (sub : H ⊆ G.E) (ok : K ⊆ G.E) (r : Routes G S K H J)
    (m : D ∈ owed G S H) :
    ∃ W ⊆ K \ H, ∃ j < levels G, scale j ≤ W.card ∧
      ∀ e ∈ W, wins H ((e,j),J e) D := by
  let A := allowed K H J D
  let T := A.powerset.filter fun U => Within G (H ∪ U) D.x D.y (limit D)
  obtain ⟨W,w,small⟩ := exists_min_image T Finset.card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,r D m⟩⟩
  obtain ⟨u,d,t,b⟩ := mem_filter.mp w
  have h := mem_powerset.mp u
  have l : W ⊆ K \ H := h.trans (filter_subset ..)
  have f : W ⊆ G.E := l.trans (sdiff_subset.trans ok)
  have pos : 0 < W.card := by
    by_contra! z
    have a := card_eq_zero.mp (Nat.eq_zero_of_le_zero z)
    rw [a,union_empty] at b
    exact (mem_filter.mp m).2 ⟨_,t,b⟩
  let j := Nat.log 2 W.card
  have lt : j < levels G := Nat.lt_succ_of_le (Nat.log_mono_right (show W.card ≤ 2*G.E.card+1
    from (card_le_card f).trans (by omega)))
  have bound : W.card ≤ 2*scale j :=
    (show W.card < 2*scale j by simpa [scale,j,pow_succ'] using Nat.lt_pow_succ_log_self (show 1 < 2 by decide) W.card).le
  refine ⟨W,l,j,lt,Nat.pow_log_le_self _ pos.ne',?_⟩
  intro e he
  obtain ⟨hx,hy⟩ := (mem_filter.mp (h he)).2
  refine ⟨hx,hy,?_⟩
  rcases through (e:=e) b with v|⟨z,hz,i,g,left,right,eq⟩
  · have a : (H ∪ W).erase e ⊆ H ∪ W.erase e := by
      intro y m
      obtain ⟨n,k⟩ := mem_erase.mp m
      exact mem_union.mpr ((mem_union.mp k).imp_right fun o => mem_erase.mpr ⟨n,o⟩)
    have bad := small (W.erase e) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans h),_,t,v.mono a⟩)
    rw [card_erase_of_mem he] at bad
    omega
  obtain ⟨_,c,u⟩ := arm sub f left ((e,j),{D.x,D.y}) bound (by simp) hz
  obtain ⟨_,a,v⟩ := arm sub f right.rev ((e,j),{D.x,D.y}) bound (by simp) hz
  exact ⟨_,by linarith,u.append v.rev⟩

theorem enough (sub : H ⊆ G.E) (ok : K ⊆ G.E) (r : Routes G S K H J)
    (m : D ∈ owed G S H) :
    1 ≤ ∑ o ∈ options (K \ H) G, value H (o,J o.1) D := by
  obtain ⟨W,s,j,lt,lo,c⟩ := many sub ok r m
  let U := W ×ˢ ({j} : Finset ℕ)
  have inc : U ⊆ options (K \ H) G := fun _ g => mem_product.mpr
    ⟨s (mem_product.mp g).1,mem_range.mpr (by rw [mem_singleton.mp (mem_product.mp g).2]; exact lt)⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => value_pos _ _ _))
  apply le_trans _ (sum_le_sum (f:=fun _ => 1/(scale j:ℝ)) (fun o ho => ?_))
  · rw [sum_const,nsmul_eq_mul,mul_one_div,one_le_div (by unfold scale; positivity)]
    simpa [U] using (Nat.cast_le (α:=ℝ)).mpr lo
  · obtain ⟨e,k⟩ := o
    obtain ⟨he,hk⟩ := mem_product.mp ho
    obtain rfl := mem_singleton.mp hk
    rw [value,ite_eq_left (c _ he)]

theorem density_bound (sub : H ⊆ G.E) (ok : K ⊆ G.E) (r : Routes G S K H J)
    (m : T ⊆ owed G S H) (best : Top H T p) :
    (T.card:ℝ) ≤ merit H T p * (levels G * load K H J:ℕ) := by
  have h := sum_le_sum (s:=T) fun D hd => enough sub ok r (m hd)
  rw [sum_const,nsmul_eq_mul,mul_one,sum_comm] at h
  have eq : levels G * load K H J = ∑ o ∈ options (K \ H) G, (J o.1).card := by
    unfold load options
    rw [sum_product,mul_sum]
    simp only [sum_const,card_range,smul_eq_mul]
  rw [eq,Nat.cast_sum,mul_sum]
  apply h.trans
  apply sum_le_sum
  intro o ho
  refine credit best (o,J o.1) (mem_product.mpr ⟨?_,mem_univ _⟩)
  obtain ⟨a,b⟩ := mem_product.mp ho
  exact mem_product.mpr ⟨ok (mem_sdiff.mp a).1,b⟩

end
end MLWAS.Continuous.Probe

