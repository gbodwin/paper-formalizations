import PortCount
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
open Layout Modular
variable {W P Q : Type} {K l : ℕ} {B : Box W P K} (R : Data B l Q)
  (F : Alphabet l) [NeZero F.modulus] (hl : 2 ≤ l) [Inhabited W] (π : Letter F ≃ P)

/-- Exact numeric recursion (order, vertices, ports per side, selected queries).
No floor or asymptotic loss is hidden in the permutation. -/
inductive Counts (l : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | base (F : Alphabet l) [NeZero F.modulus] : Counts l 1 ((l+1)*F.modulus) F.modulus
      (F.modulus*Fintype.card (Letter F))
  | stage (F : Alphabet l) [NeZero F.modulus] {k n q : ℕ} : Counts l k n (Fintype.card (Letter F)) q →
      Counts l (k+1) (2*(F.modulus*F.modulus)+(2*l-1)*(F.modulus*F.modulus*n))
        (F.modulus*F.modulus) (F.modulus*F.modulus*q)

omit [Inhabited W] in
theorem realize (b : Built l B) :
    ∃ (_ : Fintype W) (_ : Fintype P) (S : Type) (_ : Fintype S) (T : Data B l S),
      Valid T ∧ Counts l K (Fintype.card W) (Fintype.card P) (Fintype.card S) := by
  induction b with
  | base A h =>
    refine ⟨inferInstance,inferInstance,Request A,inferInstance,firstData A h,firstChain A h,?_⟩
    simp only [First,Request,X,Fintype.card_prod,Fintype.card_fin]
    exact .base A
  | @next k V U _ A _ f C h _ ih =>
    obtain ⟨v,u,S,t,T,g,p⟩ := ih
    refine ⟨inferInstance,inferInstance,Next A S,inferInstance,nextData T A h f,grow T A h f g,?_⟩
    rw [size A h f]
    rw [← Fintype.card_congr f] at p
    simp only [Start,X,Next,Fintype.card_prod,Fintype.card_fin]
    exact .stage A p

omit [Inhabited W] in
theorem finiteBound [Fintype Q] (b : Built l B) (p : Valid R)
    {H : Finset (W × W)} {β : ℕ} {ε : ℝ}
    (small : 2*H.card < Fintype.card Q) (h : B.graph.Hopset H β ε)
    (few : (2*K+1)*β ≤ (l-1)^K) :
    2*((l+1)^(K-1):ℕ) ≤ ε*(distance l K : ℝ) := by
  have hs : 2 ≤ l := by cases b <;> assumption
  obtain ⟨D,c,g,s⟩ := convert B h
  obtain ⟨q,u⟩ := R.table.missed g (c.trans_lt small)
  obtain ⟨w,z⟩ := Routes.metric B R.toRoutes q
  obtain ⟨i,m,t,v,a⟩ := s _ _ 0 w
  have eq := z.trans (congrArg Nat.cast (Built.length B b).2)
  have e := (p q).spine.lemma45 hs u t (v.trans few)
  have j : (B.graph.cost (B.port false (R.ask q false)) (B.port true (R.ask q true)) 0:ℝ) + 2*((l+1)^(K-1):ℕ) ≤ (B.graph.cost (B.port false (R.ask q false)) (B.port true (R.ask q true)) i:ℝ) := by
    exact_mod_cast e
  rw [eq,Int.cast_natCast] at a j
  linarith only [a,j]
end Ports
end
