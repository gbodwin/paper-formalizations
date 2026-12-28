import SparseV1.Route
namespace SparseV1
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable
variable {V : Type*} {G H K : SimpleGraph V} {f : ℕ → V} {a b L : ℕ}

theorem local_mult (mult : ∀ x y, G.Adj x y → K.edist x y ≤ L)
    {x y : V} {r : ℕ} (h : G.edist x y ≤ ↑r) : K.edist x y ≤ ↑(r*L) := by
  have hr := reachable_of_edist_ne_top (h.trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  have le : p.length ≤ r := ENat.natCast_le_natCast.mp (by rw [hp,hr.coe_dist_eq_edist];exact h)
  suffices ∀ {u v}, (w : G.Walk u v) → K.edist u v ≤ ↑(w.length * L) from
    (this p).trans (ENat.natCast_le_natCast.mpr (Nat.mul_le_mul_right _ le))
  intro u v w
  induction w with
  | nil => simp
  | cons e _ ih =>
    apply K.edist_triangle.trans
    apply (add_le_add (mult _ _ e) ih).trans
    rw [Walk.length_cons,Nat.succ_mul,Nat.cast_add,add_comm]

/-- A local sufficient premise for the original multiplicative graph plus strips.
Only starts of missing steps need a nearby representative. Each set can be a
diameter-two cluster or a strip on which distances are exact. -/
theorem corrected [Fintype V] [DecidableEq V] (t : Track G H f a b) (hab : a ≤ b)
    (mult : ∀ x y, G.Adj x y → K.edist x y ≤ L) (D : Family V)
    (cover : ∀ i ∈ Ico a b, ¬K.Adj (f i) (f (i+1)) →
      ∃ c ∈ D, ∃ x ∈ c, G.edist (f i) x ≤ 3)
    (kind : ∀ c ∈ D, ∀ x ∈ c, ∀ y ∈ c, K.edist x y ≤ G.edist x y ∨ G.edist x y ≤ 2) :
    K.edist (f a) (f b) ≤ ↑(b-a + (9*L+6)*D.card) := by
  let wide := fun c : Finset V => univ.filter fun z => ∃ x ∈ c, G.edist z x ≤ 3
  refine le_trans (route_with_cost (W:=8*L+6) t hab mult (D.image wide) ?_ ?_) ?_
  · intro i hi hn
    obtain ⟨c,hc,hx⟩ := cover i hi hn
    exact ⟨_,mem_image_of_mem wide hc,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  · intro c hc x hx y hy
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hc
    obtain ⟨u,hu,hxu⟩ := (mem_filter.mp hx).2
    obtain ⟨v,hv,hyv⟩ := (mem_filter.mp hy).2
    have huv : K.edist u v ≤ G.edist u v + ↑(2*L) := by
      rcases kind P hP u hu v hv with h|h
      · exact h.trans le_self_add
      exact (local_mult (r:=2) mult (by simpa using h)).trans le_add_self
    have hux : G.edist u x ≤ 3 := by rw [edist_comm];exact hxu
    have hvy : G.edist v y ≤ 3 := by rw [edist_comm];exact hyv
    have hg := (G.edist_triangle (u:=u) (v:=x) (w:=v)).trans
      (add_le_add hux ((G.edist_triangle (v:=y)).trans (add_le_add le_rfl hyv)))
    apply (K.edist_triangle (v:=u)).trans
    apply (add_le_add (local_mult (r:=3) mult (by simpa using hxu))
      ((K.edist_triangle (v:=v)).trans (add_le_add (huv.trans (add_le_add hg le_rfl))
        (local_mult (r:=3) mult (by simpa using hvy))))).trans
    rw [show (↑(8*L+6) : ℕ∞) = ↑(3*L) + 3 + 3 + ↑(2*L) + ↑(3*L) by norm_cast;omega]
    exact le_of_eq (by ac_rfl)
  rw [show L+(8*L+6) = 9*L+6 by omega]
  exact ENat.natCast_le_natCast.mpr (Nat.add_le_add_left (Nat.mul_le_mul_left _ card_image_le) _)
end SparseV1
