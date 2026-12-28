import RestorableShortestPaths.CoreGap

/-!
# Recovering final edges from fewer failures

An arc is recoverable if it has many possible source witnesses at the
lower failure budget. Two independent sufficient conditions are a large
total replacement-distance increase and a failed edge outside the suffix
window in its one-edge-less graph. Both use a common suffix argument.
-/

namespace RestorableShortestPaths.Distributed.Truncated

open Counting

universe u
variable {V : Type u} {G : Graph V} {ρ : Family V} {s t x y z : V} {f k L : Nat}
  {R F K p q a b : Route V} {e : Arc V}

def Window (L : Nat) (p : Route V) (e : Arc V) : Prop :=
  ∃ a b d, p = a ++ d :: b ∧ SameEdge e d ∧ b.length < L

theorem Window.touch (h : Window L p e) : ¬ Avoids p e := by
  obtain ⟨a,b,d,rfl,hh,_⟩ := h
  rw [avoids_append,avoids_cons]
  exact fun ho => ho.2.1 hh

theorem Window.grow {M : Nat} (h : Window L p e) (hl : L ≤ M) : Window M p e := by
  obtain ⟨a,b,d,he,hd,hb⟩ := h
  exact ⟨a,b,d,he,hd,hb.trans_le hl⟩

private theorem avoids_far (hp : Shortest G s t (a ++ e :: b)) (hl : L ≤ b.length)
    (hw : Walk G x t q) (hq : q.length ≤ L) : Avoids q e := by
  obtain ⟨u,v⟩ := e
  obtain ⟨w,hpre,hsuf⟩ := hp.walk.split
  obtain ⟨rfl,hadj,hb⟩ := hsuf.uncons
  have h₁ := hp.right hpre hsuf
  have h₂ := h₁.right (Walk.single hadj) hb
  constructor
  · intro he
    obtain ⟨c,d,rfl,_,_,hd⟩ := hw.cutArc he
    have := h₂.min _ hd
    simp only [List.length_append,List.length_cons] at hq
    omega
  · intro he
    obtain ⟨c,d,rfl,_,_,hd⟩ := hw.cutArc he
    have hh := h₁.min _ hd
    simp only [List.length_append,List.length_cons] at hq hh
    omega

theorem outside_lift (hr : RPTS G f ρ) (hs : Stable G f ρ)
    (hv : Valid G (e::K)) (hf : (e::K).length ≤ f) (hj : Reach (G.without (e::K)) s t)
    (ha : ¬ Avoids (ρ K s t) e) (hn : ¬ Window L (ρ K s t) e) :
    L < (ρ (e::K) s t).length ∧ Lift G ρ t L (e::K) K := by
  have hf' : K.length < f := hf
  have hk := hr K hv.tail (Nat.le_of_lt hf')
  have hp := hk.hit (hj.mono (fun h => h.1))
  have hx : ∃ d ∈ ρ K s t, SameEdge e d := by
    rcases not_avoids.mp ha with h | h
    · exact ⟨e,h,.inl rfl⟩
    · exact ⟨e.swap,h,.inr rfl⟩
  obtain ⟨d,hd,he⟩ := hx
  obtain ⟨a,b,heq⟩ := List.mem_iff_append.mp hd
  have hfar : L ≤ b.length := Nat.le_of_not_gt fun h => hn ⟨a,b,d,heq,he,h⟩
  constructor
  · have hl := hp.min _ ((hr _ hv hf).hit hj).walk.of_delete.1
    rw [heq,List.length_append,List.length_cons] at hl
    omega
  · intro z q hw hl
    have hw' := hw.of_delete.1
    have hq := hk.hit hw'.reach
    refine ⟨hw'.reach,hs K hv.tail hf' e (hv _ List.mem_cons_self) z t ?_⟩
    rw [heq] at hp
    have had := avoids_far hp hfar hq.walk ((hq.min _ hw').trans hl)
    rcases he with rfl | rfl
    · exact had
    · exact avoids_swap.mp had

private theorem ends_suffix (he : Ends (p ++ q) x t) (hne : q ≠ []) : Ends q x t := by
  unfold Ends at he ⊢
  rw [← List.getLast?_eq_some_iff] at he ⊢
  rwa [List.getLast?_append_of_ne_nil _ hne] at he

variable [Fintype V]

theorem Lift.many (h : Lift G ρ t L F K) (hr : RPTS G f ρ)
    (hc : FamilyConsistent G f ρ) (hv : Valid G F) (hf : F.length ≤ f)
    (hK : Valid G K) (hk : K.length ≤ k) (hj : Reach (G.without F) s t)
    (he : Ends (ρ F s t) x t) (hlong : L ≤ (ρ F s t).length) :
    L ≤ (support G ρ k t x).card := by
  classical
  have hp := (hr F hv hf).hit hj
  let i := (ρ F s t).length - L
  let p := (ρ F s t).take i
  let q := (ρ F s t).drop i
  have hq : q.length = L := by
    unfold q i
    rw [List.length_drop]
    omega
  have ht : ρ F s t = p ++ q := (List.take_append_drop i _).symm
  have hsimp := hp.simple
  unfold Simple vertices at hsimp
  rw [ht,List.map_append,List.append_assoc] at hsimp
  have hnd : (q.map Prod.fst).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp hsimp).2.1).1
  have hsub : (q.map Prod.fst).toFinset ⊆ support G ρ k t x := by
    intro z hz
    have hw := ((hr F hv hf).hit hj).walk
    rw [ht] at hw he
    obtain ⟨⟨z',y⟩,ha,hz'⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    change z' = z at hz'
    subst z'
    obtain ⟨a,b,hqeq⟩ := List.mem_iff_append.mp ha
    rw [hqeq] at ht hw he hq
    rw [← List.append_assoc] at hw he
    obtain ⟨w,hpre,hsuf⟩ := hw.split
    obtain ⟨rfl,_,_⟩ := hsuf.uncons
    have hsmall : ((w,y) :: b).length ≤ L := by
      rw [List.length_append] at hq
      omega
    obtain ⟨hre,heq⟩ := h w _ hsuf hsmall
    have hsel : ρ F w t = (w,y) :: b := by
      apply hc F hv hf hpre hsuf (.nil _)
      rw [List.append_nil,List.append_assoc]
      exact ht
    rw [mem_support]
    refine ⟨w,Finset.mem_singleton_self _,K,hK,hk,hre,?_⟩
    rw [heq,hsel]
    exact ends_suffix he (by simp)
  have hh := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnd,List.length_map,hq] at hh

theorem gap_many (hr : RPTS G f ρ) (hs : Stable G f ρ) (hi : SetIndexed G f ρ)
    (hc : FamilyConsistent G f ρ) (hv : Valid G F) (hf : F.length ≤ f)
    (hk : F.length ≤ k + 1) (hj : Reach (G.without F) s t) (he : Ends (ρ F s t) x t)
    (hg : (ρ [] s t).length + 2*L*F.length < (ρ F s t).length) :
    L ≤ (support G ρ k t x).card := by
  obtain ⟨K,hK,hlen,h⟩ := gap_lift_nil hr hs hi hv hf hj hg
  have hpos : 1 ≤ F.length := by omega
  have hle := Nat.mul_le_mul_left (2*L) hpos
  rw [Nat.mul_one] at hle
  exact h.many hr hc hv hf hK (by omega) hj he (by omega)

end RestorableShortestPaths.Distributed.Truncated
