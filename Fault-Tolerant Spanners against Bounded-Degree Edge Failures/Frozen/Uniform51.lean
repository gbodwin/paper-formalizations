prelude
import Direct51
namespace Prose51
open JointCover Coordinate Event38 Duo47 Select49 Corrected Branch38
variable {u x N t D B W f q b ρ β : Nat}
  {G K input : List (LocalGraph.E N)}

def Trivial (input : List (LocalGraph.E N)) (t f B D ρ : Nat) :=
  ∃ b, b^t≤N ∧ Rounding.result id input input f 1 (N*f*b*factor N B D ρ)

def CutAt (input : List (LocalGraph.E N)) (u W B D f x ρ : Nat) :=
  ∃ K G : List (LocalGraph.E N), K.length≤N*f*(x+1)^20*ρ ∧
    Host.Split input K G ∧ G.Nodup ∧ (∀ e ∈ G, e.1≠e.2) ∧ Expands G W (D*u) (u^20) B

def Routed (input : List (LocalGraph.E N)) (u W B D f x ρ t β : Nat) :=
  ∃ K G : List (LocalGraph.E N), Residual G input K W B u D ∧
    K.length≤N*f*(x+1)^20*ρ ∧
    ∃ b q, ∃ cs : List (List (Fin N)),
      let js := List.finRange cs.length
      let ts := cs.get
      b^t≤N ∧ q^(β*u)≤N ∧ Padded G js ts q ∧ Short G ts js (D*u) ∧
      (chosen js ts W B).length ≤ N*N ∧ Certified G input K f q W B u D js ts ∧
      K.length + allowance q N W B u D ≤ N*f*b*factor N B D ρ ∧
      reach u D ≤ (480*D*t^22)^(42*t) ∧ Physical G input K f q W B u D t b ρ js ts

theorem finish (z : Scale N t (threshold N B D) u x) (hn : 0<N)
    (ch : mode D β) (pb : 0<B) (pf : 1≤f) (fn : f≤N)
    (lw : f*x^10≤W) (up : W≤f*(x+1)^10) (nd : input.Nodup)
    (cut : CutAt input u W B D f x ρ) :
    Trivial input t f B D ρ ∨ Routed input u W B D f x ρ t β := by
  obtain ⟨K,G,priceK,split,ng,loop,ex⟩ := cut
  have pd : 0<D := by unfold mode at ch;omega
  by_cases live : 0<G.length
  · have res : Residual G input K W B u D := ⟨ex,loop,ng,live,nd,split⟩
    obtain ⟨b,q,cs,hb,pq,hq,m,pad,dia,lim,costed,budget,limit⟩ :=
      liveCase z hn ch pb pf fn lw up res priceK
    exact .inr ⟨K,G,res,priceK,b,q,cs,hb,m,pad,dia,lim,costed,budget,limit,
      solve z hn pb pd pf fn lw up res pad dia pq hq budget⟩
  have e : input ⊆ K := by
    intro a ha
    have h := (split _).mp ha
    simpa [List.length_eq_zero_iff.mp (by omega : G.length=0)] using h
  have pw : 0<W := Nat.lt_of_lt_of_le (Nat.mul_pos pf (Nat.pow_pos (by have := z.large;omega))) lw
  obtain ⟨b,hb,bound⟩ := total z hn pb pw up (Nat.zero_le _) priceK
  exact .inl ⟨b,hb,nd,⟨fun _ h => h,fun _ _ _ _ _ _ k => by rwa [Nat.mul_one]⟩,
    Nat.le_trans (nd.length_le_of_subset e) (Nat.le_trans (Nat.le_add_right _ _) bound)⟩

theorem uniform (hn : 0<N) (ht : 1≤t) (pf : 1≤f)
    (ch : mode D β) (pb : 0<B) (nd : input.Nodup) (ρ : Nat) :
    Trivial input t f B D ρ ∨
    ∃ u x W, Scale N t (threshold N B D) u x ∧
      W^(2*u)≤f^(2*u)*N ∧ f^(2*u)*N<(W+1)^(2*u) ∧
      (CutAt input u W B D f x ρ →
        Trivial input t f B D ρ ∨ Routed input u W B D f x ρ t β) := by
  by_cases cheap : t=1 ∨ N≤f ∨ N<threshold N B D^40
  · exact .inl (keep nd hn pf cheap ρ)
  have h : 2≤t ∧ f≤N ∧ threshold N B D^40≤N := by omega
  obtain ⟨u,x,z⟩ := schedule hn h.1 (Nat.le_trans (by decide) (terms N B D).1) h.2.2
  obtain ⟨W,l,r,a,b⟩ := chooseW z pf
  exact .inr ⟨u,x,W,z,l,r,finish z hn ch pb pf h.2.1 a b nd⟩
end Prose51
