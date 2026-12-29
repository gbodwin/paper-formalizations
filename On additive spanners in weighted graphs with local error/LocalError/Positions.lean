import LocalError.UnitPacking

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} {N : Network V} {s t : V}

def Start (N : Network V) {s t : V} (p : N.G.Walk s t) (e : Sym2 V) (x : V) (a : ℝ) : Prop :=
  ∃ (y : V) (h : N.G.Adj x y) (l : N.G.Walk s x) (r : N.G.Walk y t),
    e = s(x,y) ∧ p = l.append (.cons h r) ∧ N.cost l = a

def Separate (N : Network V) (x : Sym2 V → ℝ) (e f : Sym2 V) :=
  x e + N.w e ≤ x f ∨ x f + N.w f ≤ x e

theorem positions (p : N.G.Walk s t) :
    ∃ (u : Sym2 V → V) (x : Sym2 V → ℝ),
      (∀ e ∈ p.edges, N.Start p e (u e) (x e) ∧ 0 ≤ x e) ∧
      ∀ e ∈ p.edges, ∀ f ∈ p.edges, e ≠ f → N.Separate x e f := by
  classical
  induction p with
  | @nil s => exact ⟨fun _ => s,fun _ => 0,by simp,by simp⟩
  | @cons s v t a p ih =>
    obtain ⟨u,x,hx,hsep⟩ := ih
    let b := s(s,v)
    let U := fun e => if e = b then s else u e
    let X := fun e => if e = b then 0 else N.w b + x e
    have tail (e) (he : e ∈ (Walk.cons a p).edges) (hn : e ≠ b) : e ∈ p.edges :=
      (List.mem_cons.mp he).resolve_left hn
    have low (e) (he : e ∈ (Walk.cons a p).edges) (hn : e ≠ b) : X b + N.w b ≤ X e := by
      simp [X,hn,(hx e (tail e he hn)).2]
    refine ⟨U,X,?_,?_⟩
    · intro e he
      by_cases hn : e = b
      · subst e
        simp only [U,X,ite_true]
        exact ⟨⟨v,a,.nil,p,rfl,rfl,cost_nil⟩,le_rfl⟩
      obtain ⟨⟨y,h,l,r,heq,eq,hw⟩,hnn⟩ := hx e (tail e he hn)
      simp only [U,X,ite_eq_right hn]
      exact ⟨⟨y,h,.cons a l,r,heq,by rw [eq,Walk.cons_append],by rw [cost_cons,hw]⟩,
        add_nonneg (N.pos _).le hnn⟩
    · intro e he f hf hne
      by_cases h1 : e = b
      · subst e;exact Or.inl (low f hf (Ne.symm hne))
      by_cases h2 : f = b
      · subst f;exact Or.inr (low e he hne)
      have h := hsep e (tail e he h1) f (tail f hf h2) hne
      simpa [Separate,X,h1,h2,add_assoc] using h

theorem interval_bound {I : Type} (x w : I → ℝ) (S : Finset I)
    (hp : ∀ e, 0 < w e)
    (hs : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → x e + w e ≤ x f ∨ x f + w f ≤ x e)
    (a b : ℝ) (hab : a ≤ b) (h : ∀ e ∈ S, a ≤ x e ∧ x e + w e ≤ b) :
    ∑ e ∈ S, w e ≤ b-a := by
  classical
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨e,he,hm⟩ := exists_max_image S x ne
      have sub := erase_subset e S
      have h' (f) (hf : f ∈ S.erase e) : a ≤ x f ∧ x f + w f ≤ x e := by
        refine ⟨(h f (sub hf)).1,?_⟩
        exact (hs f (sub hf) e he (mem_erase.mp hf).1).resolve_right
          (not_le_of_gt ((hm f (sub hf)).trans_lt (lt_add_of_pos_right _ (hp e))))
      have bound := ih (S.erase e) (erase_ssubset he)
        (fun i hi j hj => hs i (sub hi) j (sub hj)) (x e) (h e he).1 h'
      rw [← sum_erase_add S w he]
      linarith [(h e he).2]
    rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    exact sub_nonneg.mpr hab

theorem Start.near {e f : Sym2 V} {u v : V} {a b r : ℝ} {p : N.G.Walk s t}
    (h1 : N.Start p e u a) (h2 : N.Start p f v b) (hs : N.Short p)
    {H : Finset (Sym2 V)} (h : N.Route H u v r) : a-r ≤ b ∧ b ≤ a+r := by
  obtain ⟨_,h1,l1,r1,_,p1,c1⟩ := h1
  obtain ⟨_,h2,l2,r2,_,p2,c2⟩ := h2
  obtain ⟨q,_,hq⟩ := h
  have ha := Short.left l1 (.cons h1 r1) (p1 ▸ hs) (l2.append q.reverse)
  have hb := Short.left l2 (.cons h2 r2) (p2 ▸ hs) (l1.append q)
  simp only [cost_append,cost_reverse] at ha hb
  constructor <;> linarith

end LocalError.Network
