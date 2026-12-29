import Better.StripGate
namespace Better.Balls.Strip
open Finset
variable {l w r : ℕ} {p : Bool}

theorem forced {S : Finset (Node l w)} (u v z : ↥S) (len : v.val.1.val = u.val.1.val+r)
    (short : ((net false l w).induce (S : Set _)).edist u v ≤ r)
    (hit : Via ((net false l w).induce (S : Set _)) z u v) : z.val.2 = u.val.2 := by
  let G := net false l w
  let A := G.induce (S : Set _)
  let f : A →g G := ⟨Subtype.val,fun {_ _} h => SimpleGraph.induce_adj.mp h⟩
  have both : G.edist u.val z.val + G.edist z.val v.val ≤ r :=
    (add_le_add (map_dist f u z) (map_dist f z v)).trans (hit.le.trans short)
  have left : G.edist u.val z.val ≤ r := le_trans le_self_add both
  have right : G.edist z.val v.val ≤ r :=
    le_trans le_self_add ((add_comm _ _).le.trans both)
  obtain ⟨m,a,_⟩ := ENat.le_natCast_iff.mp left
  obtain ⟨n,b,_⟩ := ENat.le_natCast_iff.mp right
  rw [a,b,← Nat.cast_add,ENat.natCast_le_natCast] at both
  by_contra diff
  have e := (movement a.le).2.2 rfl (Ne.symm diff)
  have d := (movement b.le).2.1
  omega

/-- Every column other than the center's needs its own hub. This
allows arbitrary hubs anywhere in the doubled ball. -/
theorem matching_cost (c : Node l w) (hr : 2 ≤ r) (room : c.1.val+2*r ≤ l)
    {e : ℕ} (screen : Screen (net false l w) c r e) : w ≤ e+1 := by
  classical
  let G := net false l w
  let S := ball G c (2*r)
  obtain ⟨X,small,hit⟩ := screen
  suffices cover : (univ : Finset (Fin w)) ⊆ insert c.2 (X.image (fun z => z.val.2)) by
    have count := (card_le_card cover).trans (card_insert_le _ _)
    rw [card_univ,Fintype.card_fin] at count
    exact count.trans (Nat.add_le_add_right (card_image_le.trans small) _)
  intro i _
  by_cases same : i = c.2
  · exact mem_insert.mpr (.inl same)
  let x : Node l w := (⟨c.1.val+r-1,by omega⟩,i)
  let y : Node l w := (⟨c.1.val+2*r-1,by omega⟩,i)
  have core : G.edist c x ≤ r :=
    nearby (by omega) (by simp only [x]; omega) (by simp only [x]; omega)
      (.inr (.inr (by simp only [x]; omega)))
  have rimEq : G.edist c y = ↑(2*r : ℕ) := by
    have upper : G.edist c y ≤ ↑(2*r : ℕ) :=
      nearby (by omega) (by simp only [y]; omega) (by simp only [y]; omega)
        (.inr (.inr (by simp only [y]; omega)))
    obtain ⟨m,eq,b⟩ := ENat.le_natCast_iff.mp upper
    have a := (movement eq.le).2.2 rfl (Ne.symm same)
    simp only [y] at a
    rw [eq,show m = 2*r by omega]
  let u : ↥S := ⟨x,in_ball.mpr (core.trans (ENat.natCast_le_natCast.mpr (by omega)))⟩
  let v : ↥S := ⟨y,in_ball.mpr rimEq.le⟩
  have len : y.1.val = x.1.val+r := by simp only [x,y]; omega
  let t := march (p := false) x y (.inr rfl) (by omega)
  have short : (G.induce (S : Set _)).edist u v ≤ r := by
    apply le_trans (induced_length t S _ u.property v.property)
    · exact ENat.natCast_le_natCast.mpr (by omega)
    intro j hj
    apply in_ball.mpr
    have step : G.edist x (t.atV j) ≤ j :=
      walk_bound (fun _ _ h => mem_arcs.mp h) (t.pre j hj)
    exact combine core step (by omega)
  obtain ⟨z,hz,via⟩ := hit u v core rimEq.ge
    (SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) short))
  exact mem_insert.mpr (.inr (mem_image.mpr ⟨z,hz,forced u v z len short via⟩))
end Better.Balls.Strip
