import Attend44
import PortTrade
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
open Layout Modular
variable {W P Q : Type} {K l : ℕ} {B : Box W P K} (R : Data B l Q)
  (F : Alphabet l) [NeZero F.modulus] (hl : 2 ≤ l) [Inhabited W] (π : Letter F ≃ P)

omit [Inhabited W] in
theorem corresponds (hl : 2≤l) (p : Valid R) (a : Attested R) (q : Q) (x y : W) :
    OwnPath R q x y ↔ R.table.Own q x y := by
  refine ⟨pathToTable R hl p,?_⟩
  rintro ⟨d,g,n,h,j⟩
  have w : d<K := lt_of_not_ge (fun e => n (B.cells.top e))
  exact ⟨_,g,n,a _ _ _ w h,a _ _ _ w j⟩

omit [Inhabited W] in
theorem ownership44 (hl : 2≤l) (p : Valid R) {x y : W} {a b : Q}
    (g : B.cells.IsLong x y) (i : OwnPath R a x y) (j : OwnPath R b x y) : a=b :=
  R.table.lemma44 g (pathToTable R hl p i) (pathToTable R hl p j)

omit [Inhabited W] in
theorem attestedFamily (b : Built l B) :
    ∃ (_ : Fintype W) (_ : Fintype P) (S : Type) (_ : Fintype S) (T : Data B l S),
      Valid T ∧ Attested T ∧ Counts l K (Fintype.card W) (Fintype.card P) (Fintype.card S) := by
  induction b with
  | base A h =>
    refine ⟨inferInstance,inferInstance,Request A,inferInstance,firstData A h,firstChain A h,bottomHit A h,?_⟩
    simp only [First,Request,X,Fintype.card_prod,Fintype.card_fin]
    exact .base A
  | @next k V U _ A _ f C h _ ih =>
    obtain ⟨v,u,S,t,T,g,z,p⟩ := ih
    refine ⟨inferInstance,inferInstance,Next A S,inferInstance,nextData T A h f,grow T A h f g,nextHit T A h f z,?_⟩
    rw [size A h f]
    rw [← Fintype.card_congr f] at p
    simp only [Start,X,Next,Fintype.card_prod,Fintype.card_fin]
    exact .stage A p
end Ports
end
