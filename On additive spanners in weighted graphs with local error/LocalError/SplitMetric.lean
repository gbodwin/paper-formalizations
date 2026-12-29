import LocalError.Split

noncomputable section
namespace LocalError.Network.Split
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {N : Network V} (D : N.Split)
  {H : Finset (Sym2 V)} {K : Finset (Sym2 (Option V))} {s t : V} {r : ℝ}

theorem halfRoute (H : Finset (Sym2 V)) (x : V) (hx : x = D.u ∨ x = D.v) :
    D.net.Route (D.expand H) (some x) none (D.piece x) := by
  have he : mid x ∈ D.expand H := by rcases hx with rfl|rfl <;> simp [expand]
  exact step (show D.net.G.Adj (some x) none from hx) he

theorem forward (h : N.Route H s t r) : D.net.Route (D.expand H) (some s) (some t) r := by
  obtain ⟨p,hp,hw⟩ := h
  apply Route.weaken _ hw
  clear hw
  induction p with
  | nil => rw [cost_nil]; exact refl _
  | @cons x y z a q ih =>
    rw [cost_cons]
    refine Route.trans ?_ (ih (fun e he => hp e (by simp [he])))
    by_cases he : s(x,y) = D.e
    · have hu := (D.halfRoute H D.u (.inl rfl)).trans (D.halfRoute H D.v (.inr rfl)).symm
      simp [piece,D.edge.ne.symm,D.total] at hu
      rw [he]
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hu
      · exact hu.symm
    · exact step (show D.net.G.Adj (some x) (some y) from And.intro a he)
        ((D.oldMem H s(x,y)).mpr ⟨he,hp _ (by simp)⟩)

def Projects (K : Finset (Sym2 (Option V))) (H : Finset (Sym2 V)) : Prop :=
  (∀ x y, N.G.Adj x y → s(x,y) ≠ D.e → s(some x,some y) ∈ K → s(x,y) ∈ H) ∧
  (mid D.u ∈ K → mid D.v ∈ K → D.e ∈ H)

def pending (K : Finset (Sym2 (Option V))) (H : Finset (Sym2 V)) (t : V) :
    Option V → ℝ → Prop
  | some x, r => N.Route H x t r
  | none, r => ∃ y, (y = D.u ∨ y = D.v) ∧ mid y ∈ K ∧
      ∃ b, N.Route H y t b ∧ D.piece y + b ≤ r

theorem reverseAux (h : D.Projects K H) {x y : Option V}
    (p : D.net.G.Walk x y) (hp : Uses K p) (hy : y = some t) :
    D.pending K H t x (D.net.cost p) := by
  induction p with
  | nil => subst_vars; rw [cost_nil]; exact refl _
  | @cons i j z a q ih =>
    have hi := ih (fun e he => hp e (by simp [he])) hy
    have he := hp s(i,j) (by simp)
    rw [cost_cons]
    cases i with
    | none =>
      cases j with
      | none => exact False.elim a
      | some y =>
        rw [Sym2.eq_swap] at he
        exact ⟨y,a,he,_,hi,le_rfl⟩
    | some x =>
      cases j with
      | some y =>
        have ha : N.G.Adj x y ∧ s(x,y) ≠ D.e := a
        exact (step ha.1 (h.1 x y ha.1 ha.2 he)).trans hi
      | none =>
        obtain ⟨y,hy',he',b,hb,hle⟩ := hi
        change N.Route H x t (D.piece x + D.net.cost q)
        have hx : x = D.u ∨ x = D.v := a
        by_cases hxy : x = y
        · subst x
          exact hb.weaken (by linarith [D.piece_pos y])
        have aux : N.Route H x y (D.piece x + D.piece y) := by
          rcases hx with rfl|rfl <;> rcases hy' with rfl|rfl
          · contradiction
          · rw [show D.piece D.u + D.piece D.v = N.w D.e by
              simp [piece,D.edge.ne.symm,D.total,e]]
            exact step D.edge (h.2 he he')
          · rw [show D.piece D.v + D.piece D.u = N.w D.e by
              rw [add_comm]; simp [piece,D.edge.ne.symm,D.total,e]]
            exact (step D.edge (h.2 he' he)).symm
          · contradiction
        exact (aux.trans hb).weaken (by linarith)

theorem back (h : D.Projects K H) (hr : D.net.Route K (some s) (some t) r) : N.Route H s t r := by
  obtain ⟨p,hp,hw⟩ := hr
  exact Route.weaken (D.reverseAux h p hp rfl) hw

theorem metric (he : D.e ∈ H) :
    D.net.Route (D.expand H) (some s) (some t) r ↔ N.Route H s t r := by
  refine ⟨D.back ⟨?_,fun _ _ => he⟩,D.forward⟩
  exact fun x y _ _ hm => ((D.oldMem H s(x,y)).mp hm).2

theorem connected (h : N.Connected H) : D.net.Connected (D.expand H) := by
  have reach (s : Option V) : ∃ b, D.net.Route (D.expand H) s (some D.u) b := by
    cases s with
    | none => exact ⟨_,(D.halfRoute H D.u (.inl rfl)).symm⟩
    | some x =>
      obtain ⟨p,hp⟩ := h x D.u
      exact ⟨_,D.forward ⟨p,hp,le_rfl⟩⟩
  intro s t
  obtain ⟨_,hs⟩ := reach s
  obtain ⟨_,ht⟩ := reach t
  obtain ⟨p,hp,_⟩ := hs.trans ht.symm
  exact ⟨p,hp⟩
end LocalError.Network.Split
