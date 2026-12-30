import Host5
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

open Hierarchy.High Fintype Finset
variable {k n x y q a b c C : ℕ}

def total (l t n p x y : ℕ) := 2*p+((2*l-1)*(p*n)+l*(p*(x+y))*(t-1))

theorem raiseModel (hl : 2≤l) (hg : 0<γ) (s : Model l γ k n x y q)
    (a : Fintype.card (Label F)=x) (b : Fintype.card (Label J)=y)
    (u : 0<F.modulus) (v : 0<J.modulus) :
    let p := F.modulus*J.modulus
    Model l γ (k+1) (total l (γ*(2*l-1)^(k+1)) n p x y) p p (p*q) := by
  intro z
  obtain ⟨V,X,Y,cv,cx,cy,hv,A,C,Q,h,B,sep,rfl,rfl,rfl,rfl,lo,gap,⟨L⟩,high⟩ := s
  let p := Fintype.equivOfCardEq a
  let w := Fintype.equivOfCardEq b
  let P : Unequal.Ports F J V :=
    ⟨p.toEmbedding.trans A,w.toEmbedding.trans C,fun _ _ => sep _ _⟩
  let t := γ*(2*l-1)^(k+1)
  let : Inhabited V := ⟨Classical.choice hv⟩
  have size : 2*γ+1≤t := wireBudget hg hl
  have ht : 0<t := by omega
  have sl : (2*l-1)*(dist l γ k+2*(2*l-1)^k-h) ≤ 2*t := by
    unfold t;rw [pow_succ',← width]
    exact enough hg gap
  have m := continueGap (t:=t) (l:=l) lo gap
  let U := promote F J P p w B L lo sl (fun _ => rfl) (fun _ => rfl) hl ht
  let R := nextFloor F J P p w B L lo sl (fun _ => rfl) (fun _ => rfl) hl ht
  have H : Upper.Girth (masked U (fun _ => True)) γ :=
    promoteHigh F J P p w B L (fun _ => rfl) (fun _ => rfl) hl ht lo sl high (by omega) size
  let a0 : Site F J := (⟨0,u⟩,⟨0,v⟩)
  have order : Fintype.card (Expanded F J t V) =
      total l t (Fintype.card V) z (Fintype.card X) (Fintype.card Y) := by
    rw [Unequal.count,a,b];rfl
  unfold Model
  rw [← formula]
  generalize e : γ*(2*l-1)^(k+1)=j
  rw [pow_succ']
  subst j
  exact ⟨Expanded F J t V,Site F J,Site F J,inferInstance,inferInstance,inferInstance,
    ⟨start F J t a0⟩,⟨start F J t,fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2⟩,
    ⟨last F J t,fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2⟩,_,_,U,
    fun _ _ e => Bool.false_ne_true (Prod.mk.inj (Sum.inl.inj e)).1,order,by simp [Site,z],
    by simp [Site,z],number F J p w hl,m.1,m.2,⟨R⟩,H⟩

theorem fitModel (hl : 2≤l) (hg : 0<γ) (s : Model l γ k n x y q)
    (a : x≤Fintype.card (Label F)) (b : y≤Fintype.card (Label J))
    (u : 0<F.modulus) (v : 0<J.modulus) :
    let p := F.modulus*J.modulus
    Model l γ (k+1) (total l (γ*(2*l-1)^(k+1)) n p x y) p p (p*q) := by
  obtain ⟨A,j,_,⟨e⟩⟩ := Unequal.choose F (univ : Finset (Fin x)) (by simpa using a)
  obtain ⟨B,r,_,⟨g⟩⟩ := Unequal.choose J (univ : Finset (Fin y)) (by simpa using b)
  have m := raiseModel A B hl hg s (by simpa using Fintype.card_congr e)
    (by simpa using Fintype.card_congr g) (by rwa [j]) (by rwa [r])
  rw [j,r] at m
  exact m
end Tower
end
