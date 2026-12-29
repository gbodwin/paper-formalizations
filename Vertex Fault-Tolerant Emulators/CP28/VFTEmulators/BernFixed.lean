import VFTEmulators.BernTarget
namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000

variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {N : V → Finset V}
  {x y : V} {F : Finset V} {d f : ℕ}
local notation "n₀" => Fintype.card V

theorem fixed (ok : Legal G d N) :
    (∀ A, valid G N F x y A) ∨
    ∃ i j, i ∉ F ∧ j ∉ F ∧ dense G d i ∧ dense G d j ∧
      ∀ A, valid G N F i j A → valid G N F x y A := by
  rcases lt_or_eq_of_le (le_top : dist G unitW F x y ≤ ⊤) with fin|top
  · obtain ⟨m,eq,p⟩ := attained (fun _ _ _ => unit_nat) fin
    rcases first_dense _ (light ok) p with ⟨l,_⟩|⟨u,b,c,hu,l,_,pu,e⟩
    · left;intro A;unfold valid;rw [eq]
      exact (antitone subset_union_left _ _ _ _).trans (l.trans le_self_add)
    rcases first_dense _ (light ok) pu.back with ⟨_,r⟩|⟨v,a,t,hv,_,r,pv,q⟩
    · left;intro A;unfold valid;rw [eq,← e]
      exact (antitone subset_union_left _ _ _ _).trans
        (((tri _ _ F x u y).trans (add_le_add l r)).trans le_self_add)
    right
    refine ⟨u,v,pu.start,pv.start,hu,hv,?_⟩
    intro A win
    unfold valid at *
    rw [eq,← e,add_assoc]
    apply (tri _ _ F x u y).trans
    apply add_le_add ((antitone subset_union_left _ _ _ _).trans l)
    have w := win.trans (add_le_add (dist_le pv.back) le_rfl)
    exact (tri _ _ F u v y).trans ((add_le_add w ((antitone subset_union_left _ _ _ _).trans r)).trans_eq
      (by rw [← q];ac_rfl))
  left;intro A;unfold valid;rw [top,top_add];exact le_top
theorem target (ok : Legal G d N) (hf : F.card ≤ f) (large : 2*f ≤ d) :
    (∀ A, valid G N F x y A) ∨
    ∃ T ⊆ coins V, d^2 ≤ 4*T.card ∧ ∀ A, ¬Disjoint A T → valid G N F x y A := by
  rcases fixed (x:=x) (y:=y) (F:=F) ok with done1|⟨i,j,a,b,di,dj,carry⟩
  · exact .inl done1
  by_cases k : Disjoint (N i \ F) (N j \ F)
  · right
    refine ⟨_,coinBox k,?_,?_⟩
    · rw [sizeBox k,pow_two]
      exact (Nat.mul_le_mul (leftCount ok large hf di) (leftCount ok large hf dj)).trans_eq (by ring)
    intro A hit
    obtain ⟨e,m,g⟩ := not_disjoint_iff.mp hit
    obtain ⟨⟨u,v⟩,w,rfl⟩ := mem_image.mp g
    exact carry A (viaBox ok a b (mem_product.mp w).1 (mem_product.mp w).2 (.inr m))
  obtain ⟨u,m,g⟩ := not_disjoint_iff.mp k
  exact .inl (fun A => carry A (viaBox ok a b m g (.inl rfl)))

end
end VFTEmulators.Bern
