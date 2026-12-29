import SubsetFT.Conditional
namespace SubsetFT.Attach.Box
open Rect
variable {n g m : Nat}

/-- It suffices to quantify over symmetric non-faulty preservers
in the undirected rectangle hypothesis. -/
theorem symmetric_input (F : Box n g) (sym : Symm F.G) :
    F.forces false m ↔ ∀ H, Sub H F.G → Symm H →
      (∀ u, u ∈ F.S → ∀ v, v ∈ F.T → Within H (unit n) u v (F.d u v)) →
      AtLeast false H m := by
  constructor
  · exact fun p H sub _ => p H sub
  intro p H sub dist L cov
  let R : Rel n := fun u v => H u v ∨ H v u
  apply p R (fun _ _ e => e.elim (fun a => sub a) (fun b => sym (sub b)))
    (fun _ _ e => e.symm) _ L
  · rintro u v (e|e)
    · exact cov e
    rcases cov e with h|⟨_,h⟩
    · exact .inr ⟨rfl,h⟩
    exact .inl h
  intro u hu v hv
  obtain ⟨_,q,k⟩ := dist u hu v hv
  exact ⟨_,q.mono (fun _ _ e => .inl e),k⟩
end SubsetFT.Attach.Box
namespace SubsetFT.Path
open Directed Sharp Rect Scale Std
variable {n : Nat} {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {s t x y u v : Fin n} {G : Rel n} {p : Fin n → Fin n}
variable {a b c : A} {w : Cost n A} {H : Edges n} {X S W : Hit.V n}


/-- Allow zero weights when the reference tree breaks ties by hop count. -/
theorem nonnegative25 (nn : Nonnegative G w) (out : Out G (tree G p) (refineCost w) s)
    (ct : ∀ i j, tree G p i j → (i,j) ∈ H)
    (nx : X.Nodup) (nd : S.Nodup)
    (below : ∀ x, x ∈ X → Below G (refineCost w) s p y x) :
    let N := (branch G (refineCost w) s p y).length
    ∃ Z : Edges n, Z.length^4 ≤ 588^4*N^4*S.length^3*X.length^2 ∧
      Preserves G (keep G (Z ++ H)) w (rootPairs s S) (Plan.restricted X) := by
  have pos : Positive G (refineCost w) := fun _ _ e h => Nat.not_succ_le_zero 0 (h.2 (nn e))
  obtain ⟨Z,l,k⟩ := (Plan.mk G (refineCost w) s p H pos out ct).proposition25 y X S nx nd below
  exact ⟨Z,l,k.drop⟩

/-- The second half of Lemma 27, independently of the false first inclusion. -/
theorem exclusion27 {z : Fin n} {L a b : Nat}
    (hx : level G s x < level G s y + L)
    (hz : level G s y + 2*L ≤ level G s z)
    (q : Walk G (unit n) s u a) (bd : a ≤ level G s x + 1)
    (short : b+1 < L) (r : Through G (unit n) u v b t) :
    ¬Below G (unit n) s p z t := by
  intro h
  obtain ⟨i,j,l,_,eq⟩ := r
  obtain ⟨_,_,_,st⟩ := onPath h
  have := st.2 (q.append l)
  omega
end SubsetFT.Path
