import MLWAS.Progress
namespace MLWAS.Repair
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j a b k c N : ℕ} {D : Trip G}

variable [Fintype V] {w : Weights V} {g : ℕ} {p : Param V}

theorem low_or_dense (good : Reliable G (pick G w) (4*g) p.B H)
    (m : Miss H D) (high : ¬LowCost w g H D) :
    ∃ j < levels G, p.B * scale j ≤ (region H D (scale j)).card := by
  by_contra! thin
  let c := 4*g
  let N := mass G w
  let draw := pick G w
  let B := p.B
  have dim : 0 < levels G := Nat.succ_pos _
  have small : ∀ j ∈ range (levels G),
      (levels G:ℝ)*c*(∑ i, band H D j (draw i)) < N := by
    intro j hj
    have val := thin j (mem_range.mp hj)
    have size := (label_size H D (scale j)).trans (Nat.mul_le_mul_right (width G) val.le)
    rw [mul_right_comm B] at size
    have h := good j (mem_range.mp hj) _ size (missed m _)
    rw [fee_sum,← mul_div_assoc, div_lt_iff₀ (by unfold scale; positivity)]
    exact_mod_cast h
  have fail := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr dim.ne') small
  rw [← mul_sum,sum_comm,sum_const,card_range,nsmul_eq_mul] at fail
  have ge : (N:ℝ) ≤ c * ∑ i, toll H D (draw i) := le_of_not_gt high
  have bad := mul_le_mul_of_nonneg_left ge (Nat.cast_nonneg (α := ℝ) (levels G))
  rw [← mul_assoc] at bad
  exact fail.not_ge bad

def Retry (G : Graph V) (S : Finset V) (p : Param V) (w : Weights V)
    (g : ℕ) (H : Edges V) :=
  ¬Spans G (finish G H S p) (2*G.W) S ∧
    ∃ D : Trip G, D.x ∈ S ∧ D.y ∈ S ∧ Miss (finish G H S p) D ∧ ¬LowCost w g H D

theorem miss_base (h : Miss (finish G H S p) D) : Miss H D := by
  rintro ⟨_,l,q⟩
  exact h ⟨_,l,q.mono subset_union_left⟩

theorem cannot_retry (good : Reliable G (pick G w) (4*g) p.B H) :
    ¬ Retry G S p w g H := by
  rintro ⟨_,D,hx,hy,r,high⟩
  let x := D.x
  let y := D.y
  have eq : x ≠ y := by
    intro e
    apply r
    change Within G _ x y _
    rw [e]
    exact ⟨0,Nat.zero_le _,.nil _⟩
  have a : x ∈ active G S := mem_filter.mpr ⟨hx,y,hy,Ne.symm eq,_,D.path⟩
  have b : y ∈ active G S := mem_filter.mpr ⟨hy,x,hx,eq,_,D.path.rev⟩
  let e : ↥(demandsReach G univ) := ⟨(x,y),mem_filter.mpr ⟨mem_univ _,_,D.path⟩⟩
  have ed : demandTrip G univ e = D := by
    have eq' := Nat.le_antisymm ((demandTrip G univ e).shortest _ D.path)
      (D.shortest _ (demandTrip G univ e).path)
    have same : ∀ a b : Trip G, a.x = b.x → a.y = b.y → a.len = b.len → a = b := by
      rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
      simp
      grind
    exact same _ _ rfl rfl eq'
  have h : H ⊆ finish G H S p := subset_union_left
  obtain ⟨j,hj,sz⟩ := low_or_dense good (miss_base r) high
  have mem : region H D (scale j) ∈ tasks G H p.B (scale j) :=
    mem_filter.mpr ⟨mem_image.mpr ⟨e,mem_attach ..,by exact congrArg (fun d => region H d (scale j)) ed⟩,sz⟩
  obtain ⟨z,hz,hc⟩ := (choose_hubs G H p.pos p.sq (scale j)
    (by unfold scale; positivity)).choose_spec.2 _ mem
  obtain ⟨i,live,cheap⟩ := (mem_filter.mp hc).2
  have sub : attachAll G H (active G S) (hubsAt G H p j) (scale j) ⊆ finish G H S p :=
    fun _ he => mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr hj,he⟩)
  obtain ⟨⟨i1,i2⟩,j1,j2⟩ := live.window
  unfold total left right at cheap
  obtain ⟨u,hu,q⟩ := route h sub (x := D.x) a hz live.left i1 i2 (by omega)
  obtain ⟨v,hv,w⟩ := route h sub (x := D.y) b hz live.right j1 j2 (by omega)
  have := live.time
  exact r ⟨u+v,by omega,q.append w.rev⟩

theorem retry_count (hm : 0 < mass G w) (p : Param V) (S : Finset V) (g : ℕ) :
    (univ.filter fun u : Fin (reps G p.B (4*g)) → Fin (mass G w) =>
      Retry G S p w g (imageOf (pick G w) u)).card * 2 ≤ (mass G w)^reps G p.B (4*g) := by
  obtain ⟨a,b⟩ := reliable_draw hm p.pos G (pick G w) (4*g)
  apply le_trans _ a
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro u hu
  by_contra n
  exact cannot_retry (b u n) (mem_filter.mp hu).2

theorem missed_pair (sub : H ⊆ G.E) (fail : ¬Spans G H (2*G.W) S) :
    ∃ D : Trip G, D.x ∈ S ∧ D.y ∈ S ∧ Miss H D := by
  by_contra! covers
  apply fail
  refine ⟨sub,?_⟩
  intro x hx y hy d path
  let e : ↥(demandsReach G univ) := ⟨(x,y),mem_filter.mpr ⟨mem_univ _,_,path⟩⟩
  let D := demandTrip G univ e
  have h : Within G H D.x D.y (limit D) := by_contra fun r => covers D hx hy r
  obtain ⟨_,l,u⟩ := h
  exact ⟨_,u,l.trans (Nat.add_le_add_right (D.shortest d path) _)⟩

end
end MLWAS.Repair
