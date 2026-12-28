import SparseV1.Bridge
namespace SparseV1
open Finset SimpleGraph SlackSparsification SlackSparsification.SubsetPlusTwo
attribute [local instance] Classical.propDecidable
variable {V : Type*} {G E K : SimpleGraph V} {x y : V}

/-- Each retained undirected edge receives the input distance of its endpoints. -/
noncomputable def weight (G : SimpleGraph V) {x y : V} : E.Walk x y → ℕ∞
  | .nil => 0
  | .cons (u := u) (v := v) _ p => G.edist u v + weight G p

noncomputable def weighted (G E : SimpleGraph V) (x y : V) : ℕ∞ :=
  ⨅ p : E.Walk x y, weight G p

theorem noncontract (G E : SimpleGraph V) (x y : V) : G.edist x y ≤ weighted G E x y := by
  apply le_iInf
  intro p
  induction p with
  | nil => simp [weight]
  | cons h p ih => exact G.edist_triangle.trans (add_le_add le_rfl ih)

theorem weight_append {z : V} (p : E.Walk x y) (q : E.Walk y z) :
    weight G (p.append q) = weight G p + weight G q := by
  induction p with
  | nil => simp [weight]
  | cons h p ih => simp [weight,ih,add_assoc]

theorem lift_path (h : K ≤ G) (k : K ≤ E) (hr : K.Reachable x y) :
    ∃ p : E.Walk x y, weight G p = K.edist x y := by
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  refine ⟨p.mapLe k,?_⟩
  rw [← hr.coe_dist_eq_edist, ← hp]
  clear hr hp
  induction p with
  | nil => simp [Walk.mapLe,weight]
  | @cons u v w a p ih =>
    change G.edist u v + weight G (p.mapLe k) = _
    rw [ih,edist_eq_one_iff_adj.mpr (h a),Walk.length_cons,Nat.cast_succ,add_comm]

theorem shortcut (h : K ≤ G) (k : K ≤ E) {u v : V} (edge : u ≠ v → G.Reachable u v → E.Adj u v) :
    weighted G E x y ≤ K.edist x u + (G.edist u v + 2) + K.edist v y := by
  by_cases h1 : K.Reachable x u
  case neg => simp [edist_eq_top_of_not_reachable h1]
  by_cases h2 : K.Reachable v y
  case neg => simp [edist_eq_top_of_not_reachable h2]
  by_cases h3 : G.Reachable u v
  case neg => simp [edist_eq_top_of_not_reachable h3]
  obtain ⟨p,hp⟩ := lift_path h k h1
  obtain ⟨q,hq⟩ := lift_path h k h2
  have hm : ∃ r : E.Walk u v, weight G r = G.edist u v := by
    by_cases he : u = v
    · subst v;exact ⟨.nil,by simp [weight]⟩
    exact ⟨.cons (edge he h3) .nil,by simp [weight]⟩
  obtain ⟨r,hr⟩ := hm
  apply iInf_le_of_le ((p.append r).append q)
  rw [weight_append,weight_append,hp,hq,hr]
  exact add_le_add (add_le_add le_rfl le_self_add) le_rfl

variable [Fintype V] [DecidableEq V]
noncomputable local instance (priority := high) (G : SimpleGraph V) : Fintype G.edgeSet :=
  G.fintypeEdgeSet

def Emulates (G E : SimpleGraph V) (size err : ℕ) : Prop :=
  E.edgeFinset.card ≤ size ∧ (∀ x y, E.Adj x y → G.Reachable x y) ∧
  ∀ x y, G.edist x y ≤ weighted G E x y ∧ weighted G E x y ≤ G.edist x y + err

theorem emulator (G : SimpleGraph V) {m e : ℕ} (he : 0 < e) (hm : 0 < m) :
    ∃ E, Emulates G E (8*Fintype.card V*e + terminals (Fintype.card V) m e ^ 2)
      (error (Fintype.card V) (rad m e)) := by
  obtain ⟨K,T,hk,hsize,ht,hroute⟩ := prepare G he hm
  let R := (T ×ˢ T).filter fun p => G.Reachable p.1 p.2
  let F := R.image fun p => s(p.1,p.2)
  let E := K ⊔ graphOfEdges F
  have sub : K ≤ E := le_sup_left
  refine ⟨E,?_,?_,?_⟩
  · unfold E;rw [edges_sup]
    apply (card_union_le _ _).trans
    apply Nat.add_le_add hsize
    exact (graphOfEdges_card_le F).trans (card_image_le.trans ((card_filter_le _ _).trans
      (by rw [card_product,sq]; exact Nat.mul_le_mul ht ht)))
  · intro x y h
    rcases h with h|h
    · exact (hk h).reachable
    have hs : s(x,y) ∈ F := h.1
    obtain ⟨⟨u,v⟩,hr,eq⟩ := mem_image.mp hs
    have hr' : G.Reachable u v := (mem_filter.mp hr).2
    change s(u,v) = s(x,y) at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hr'
    · exact hr'.symm
  intro x y
  refine ⟨noncontract _ _ _ _,?_⟩
  rcases hroute x y with hh | ⟨u,hu,v,hv,hh⟩
  · by_cases hr : K.Reachable x y
    · obtain ⟨p,hp⟩ := lift_path hk sub hr
      exact iInf_le_of_le p (hp.trans_le hh)
    exact (le_top.trans ((edist_eq_top_of_not_reachable hr).symm.trans_le hh))
  apply le_trans (shortcut hk sub (u := u) (v := v) ?_) hh
  intro hne hr
  exact Or.inr ⟨mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,hr⟩,rfl⟩,hne⟩

theorem spanner (G : SimpleGraph V) {m e s : ℕ} (he : 0 < e) (hm : 0 < m)
    (hs : 0 < s) (hT : terminals (Fintype.card V) m e ≤ s^2) :
    ∃ K, Spans G K (8*Fintype.card V*e + 8*Fintype.card V*s)
      (error (Fintype.card V) (rad m e)) := by
  obtain ⟨K,T,hk,hsize,ht,hroute⟩ := prepare G he hm
  obtain ⟨F,hF,hc,hpair⟩ := integer_subset_construction G T s hs (ht.trans hT)
  let E := K ⊔ F
  have sub : K ≤ E := le_sup_left
  have hg : E ≤ G := sup_le hk hF
  refine ⟨E,hg,?_,?_⟩
  · unfold E;rw [edges_sup]
    exact (card_union_le _ _).trans (Nat.add_le_add hsize hc)
  intro x y
  refine ⟨edist_anti hg,?_⟩
  rcases hroute x y with hh|⟨u,hu,v,hv,hh⟩
  · exact (edist_anti sub).trans hh
  apply (E.edist_triangle (v := v)).trans
  exact (add_le_add ((E.edist_triangle (v := u)).trans
    (add_le_add (edist_anti sub) ((edist_anti (show F ≤ E from le_sup_right)).trans
      (hpair u hu v hv)))) (edist_anti sub)).trans hh

theorem terminal_square {n e m : ℕ} (he : 0 < e) (hn : 0 < n)
    (h : n ≤ threshold m e ^ 2 * e) :
    terminals n m e ^ 2 ≤ 10 * n * e * rounds n ^ 2 := by
  let j := 2*n/threshold m e
  have h1 : j * threshold m e ≤ 2*n := Nat.div_mul_le_self _ _
  have h2 : j^2 ≤ 4*n*e := by
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ ≤ j^2 * (threshold m e ^ 2 * e) := Nat.mul_le_mul_left _ h
      _ = (j * threshold m e)^2 * e := by ring
      _ ≤ (2*n)^2 * e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 _)
      _ = _ := by ring
  have h3 : 1 ≤ n*e := Nat.mul_pos hn he
  unfold terminals
  rw [mul_pow]
  apply Nat.mul_le_mul_right
  change (j+1)^2 ≤ _
  have hj : j ≤ j^2 := by nlinarith
  nlinarith

theorem terminal_linear {n e m : ℕ} (he : 0 < e)
    (h : n ≤ threshold m e * e^2) :
    terminals n m e ≤ (3*e*rounds n)^2 := by
  have h1 : 2*n/threshold m e ≤ 2*e^2 := Nat.div_le_of_le_mul
    (by rw [mul_left_comm];exact Nat.mul_le_mul_left 2 h)
  have h2 : 2*n/threshold m e + 1 ≤ (3*e)^2 := by nlinarith
  have hr : 1 ≤ rounds n := by unfold rounds scale;omega
  unfold terminals
  rw [mul_pow]
  exact Nat.mul_le_mul h2 (by nlinarith)

theorem theorem_two (G : SimpleGraph V) {m e : ℕ} (he : 0 < e) (hm : 0 < m)
    (hn : 0 < Fintype.card V) (hs : Fintype.card V ≤ threshold m e ^ 2 * e) :
    ∃ E, Emulates G E (8*Fintype.card V*e +
        10*Fintype.card V*e*rounds (Fintype.card V)^2)
      (error (Fintype.card V) (rad m e)) := by
  obtain ⟨E,hc,hr,hd⟩ := emulator G he hm
  exact ⟨E,hc.trans (Nat.add_le_add_left (terminal_square he hn hs) _),hr,hd⟩

theorem theorem_three (G : SimpleGraph V) {m e : ℕ} (he : 0 < e) (hm : 0 < m)
    (hs : Fintype.card V ≤ threshold m e * e^2) :
    ∃ K, Spans G K (8*Fintype.card V*e +
        8*Fintype.card V*(3*e*rounds (Fintype.card V)))
      (error (Fintype.card V) (rad m e)) := by
  exact spanner G he hm (by unfold rounds scale;positivity) (terminal_linear he hs)

end SparseV1
