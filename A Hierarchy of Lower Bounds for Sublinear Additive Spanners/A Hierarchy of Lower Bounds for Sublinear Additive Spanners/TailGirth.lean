import Tips2
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Hierarchy.High Hierarchy.Upper Finset
variable {left : X → V} {right : Y → V} {A : Finset (X × Y)}
  (B : Basis V left right A d r)

theorem tailGirth (g : Girth (masked B (fun _ => True)) γ) (t : ℕ) :
    Girth (masked (tips B t) (fun _ => True)) γ := by
  apply high_of_lower
  intro W thick live
  obtain ⟨x,m,top⟩ := exists_max_image W (fun y => y.2.val) live
  have z : x.2.val=0 := by
    by_contra ne
    obtain ⟨y,h,⟨e,_⟩,bad⟩ := thick x m (x.1,⟨x.2.val-1,by omega⟩)
    have k : y.2.val≤x.2.val := top y h
    rcases e with ⟨a,_⟩|⟨a,b⟩
    · contradiction
    exact bad (Prod.ext a.symm (Fin.ext (by change y.2.val=x.2.val-1;omega)))
  have zero (v) (h : v ∈ W) : v.2.val=0 := Nat.eq_zero_of_le_zero (le_trans (top v h) z.le)
  apply le_trans _ (card_image_le (s:=W) (f:=Prod.fst))
  refine High.lower g ?_ (live.image _)
  intro v h a
  obtain ⟨u,b,rfl⟩ := mem_image.mp h
  obtain ⟨w,f,⟨e,j⟩,k⟩ := thick u b (a,0)
  have p := zero u b
  have q := zero w f
  have y : u.2=w.2 := Fin.ext (p.trans q.symm)
  rcases e with ⟨_,_,e⟩|⟨_,e⟩
  · exact ⟨_,mem_image_of_mem _ f,⟨e,fun i => j (Prod.ext i y)⟩,
      fun i => k (Prod.ext i (Fin.ext q))⟩
  omega

theorem outputTips {k n x y q N z : ℕ} {f : ℕ → ℝ} (s : Model l γ k n x y q)
    (le : n*(t+1)≤N) (O : High.Oracle (Fin N) γ f z)
    (hf : f (t+dist l γ k)<((t+dist l γ k+2*(2*l-1)^k:ℕ):ℝ)) : q≤z := by
  obtain ⟨V,X,Y,cv,cx,cy,hv,a,b,A,h,B,_,rfl,_,_,rfl,_,_,_,g⟩ := s
  obtain ⟨ι⟩ : Nonempty (Tips V t ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Tips] using le)
  exact restricted _ (tailGirth B g t) ι O hf

end Tower
end
