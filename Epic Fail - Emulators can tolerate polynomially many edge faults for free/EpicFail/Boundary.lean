import EpicFail.UnorderedBlocks
import EpicFail.FreeFive
import EpicFail.Complexity

namespace EpicFail.Odd

theorem no_one_meet {V : Type*} [DecidableEq V] (H : Edges V) (r : Sym2 V → ℕ)
    (B : Blocks V) : ExactMeets H r B 0 ∅ := by
  intro e
  constructor
  · simp
  rintro ⟨_,_,⟨ne,u,v,w,z,p,q,c,d,hp,hq,eq,eq2,rfl,rfl⟩,_⟩
  have ap := List.eq_nil_of_length_eq_zero hp.left
  have aq := List.eq_nil_of_length_eq_zero hp.right
  have ac := List.eq_nil_of_length_eq_zero hq.left
  have ad := List.eq_nil_of_length_eq_zero hq.right
  subst p q c d
  change u = w at eq
  change v = z at eq2
  subst u v
  exact (ne rfl).elim

theorem polynomial_identity (h : ℕ) :
    2*polyFactor h = 480*(h+1) + 6635520*(24+120*h*(h+1)^2)*(h+1) := by
  unfold polyFactor polyRoot
  ring

end EpicFail.Odd

namespace EpicFail.Search
variable {V : Type} [LinearOrder V] [Fintype V] {E : Edges V} {w : Weight V}
  {h f b : ℕ} {L : List (Sym2 V)} {xs : List V}

theorem build_with_cost (full : ∀ x, x ∈ xs) (simple : ∀ a, s(a,a) ∉ E)
    (hL : L.toFinset = E) (hn : L.Nodup) (hs : Sorted L w)
    (budget : Odd.Budget (Fintype.card V) f (2*h+1) (h+1) b) :
    let R := buildC xs (2*h+1) f L
    R.1 ⊆ E ∧ EFT E R.1 w f (2*(2*h+1)-1) ∧
      R.1.card ≤ Odd.polyFactor h * ((2*(2*h+1)-1)*b) ∧
      R.2 ≤ E.card * loopCost xs.length E.card := by
  obtain ⟨sub,eft,hi,B,hd,hb⟩ := algorithm_two full simple hL hn hs (by omega : 0 < 2*h+1) f
  have no : ∀ x, s(x,x) ∉ L := fun x hx => simple x (hL ▸ List.mem_toFinset.mpr hx)
  obtain ⟨eq,cost⟩ := build_spec full (2*h+1) f L no
  have size := Odd.poly_sparsity (fun a ha => simple _ (sub ha)) hi hd hb
    (scale (by omega) (by omega) budget)
  rw [← List.toFinset_card_of_nodup hn,hL] at cost
  dsimp only
  rw [eq]
  exact ⟨sub,eft,size,cost⟩

/-- A one-edge test where restoring just the failed direct edge would
report an inadmissibly short path. -/
theorem adjacent :
    let J : Edges Bool := {s(false,true)}
    let L := [s(false,true)]
    test J [false,true] false true 3 2 L = none ∧
      search J [false,true] false true 2 = some [true] ∧
      Cover.Feasible (Request J false true 3 2) L.toFinset := by
  have full : ∀ x : Bool, x ∈ [false,true] := by decide
  exact ⟨by decide,by decide,yes full (by decide) (by decide)⟩

end EpicFail.Search

namespace EpicFail.Review
theorem oversized {V : Type} [DecidableEq V] [Fintype V] {n : ℕ}
    (sz : Fintype.card V = n) (hn : 0 < n) (E : Edges V) (w : Weight V) (f k C : ℕ)
    (hk : 0 < k) (large : C*n < f) :
    ∃ H, EFT E H w f (2*k-1) ∧ C*H.card < n*f ∧ C*H.card^2 < n^3*f := by
  obtain ⟨H,_,eft,_⟩ := greedy_certificate E w f k hk
  have le := Two.simple_size H
  rw [sz] at le
  refine ⟨H,eft,?_,?_⟩
  · exact (Nat.mul_le_mul_left _ le).trans_lt (lt_of_eq_of_lt
      (by ring : C*n^2 = n*(C*n)) (Nat.mul_lt_mul_of_pos_left large hn))
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)).trans_lt (lt_of_eq_of_lt
      (by ring : C*(n^2)^2 = n^3*(C*n)) (Nat.mul_lt_mul_of_pos_left large (by positivity)))
end EpicFail.Review
