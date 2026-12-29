prelude
import Cover55
namespace Pack55
open JointCover Coordinate Event38 Duo47 Select49 Corrected Branch38 ClusterLaw Prose51 Repair52
variable {u x N t D B W f q b ρ β : Nat}
  {G K input : Graph N}

def cutOK (input : Graph N) (u W B D f x ρ : Nat) (p : Graph N × Graph N) :=
  let (K,G) := p
  K.length≤N*f*(x+1)^20*ρ ∧ Host.Split input K G ∧ G.Nodup ∧
    (∀ e ∈ G, e.1≠e.2) ∧ Expands G W (D*u) (u^20) B

def after (input : Graph N) (W B u D x : Nat) (p : Graph N × Graph N) :=
  if 0<p.2.length then run p.2 input p.1 W B u D x else [input]

theorem afterCut (z : Scale N t (threshold N B D) u x) (hn : 0<N)
    (ch : mode D β) (pb : 0<B) (pf : 1≤f) (fn : f≤N)
    (lw : f*x^10≤W) (up : W≤f*(x+1)^10) (nd : input.Nodup)
    {p : Graph N × Graph N} (ok : cutOK input u W B D f x ρ p) :
    risk (after input W B u D x p) (success input f t B D ρ) (N*N*2) (N^5) := by
  obtain ⟨K,G⟩ := p
  obtain ⟨priceK,split,ng,loop,ex⟩ := ok
  unfold after
  split
  next live => exact packLive z hn ch pb pf fn lw up ⟨ex,loop,ng,live,nd,split⟩ priceK
  next live =>
    change ¬0<G.length at live
    have e : input ⊆ K := by
      intro a ha
      have h := (split _).mp ha
      simpa [List.length_eq_zero_iff.mp (by omega : G.length=0)] using h
    have pw : 0<W := Nat.lt_of_lt_of_le (Nat.mul_pos pf (Nat.pow_pos (by have := z.large;omega))) lw
    obtain ⟨b,hb,bound⟩ := total z hn pb pw up (Nat.zero_le _) priceK
    have pd : 0<D := by unfold mode at ch;omega
    have pt : 0<t := by have := z.le;have := z.two;omega
    have sc : 1 ≤ Transfer54.stretch D t :=
      Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) pd) (Nat.pow_pos pt))
    refine sure ⟨b,hb,nd,⟨fun _ h => h,?_⟩,
      Nat.le_trans (nd.length_le_of_subset e) (Nat.le_trans (Nat.le_add_right _ _) bound)⟩
    intro F _ _ i j l w
    obtain ⟨l',a,b',e'⟩ := w
    exact ⟨l',a,Nat.le_trans b' (Nat.le_mul_of_pos_right _ sc),e'⟩

theorem schedule13 (hn : 0<N) (ht : 1≤t) (pf : 1≤f)
    (ch : mode D β) (pb : 0<B) (nd : input.Nodup) (ρ : Nat) :
    Trivial input t f B D ρ ∨
    ∃ u x W, 2≤t ∧ Scale N t (threshold N B D) u x ∧
      W^(2*u)≤f^(2*u)*N ∧ f^(2*u)*N<(W+1)^(2*u) ∧
      ∀ p, cutOK input u W B D f x ρ p →
        risk (after input W B u D x p) (success input f t B D ρ) (N*N*2) (N^5) := by
  by_cases cheap : t=1 ∨ N≤f ∨ N<threshold N B D^40
  · exact .inl (keep nd hn pf cheap ρ)
  have h : 2≤t ∧ f≤N ∧ threshold N B D^40≤N := by omega
  obtain ⟨u,x,z⟩ := schedule hn h.1 (Nat.le_trans (by decide) (terms N B D).1) h.2.2
  obtain ⟨W,l,r,a,b⟩ := chooseW z pf
  exact .inr ⟨u,x,W,h.1,z,l,r,fun _ => afterCut z hn ch pb pf h.2.1 a b nd⟩
end Pack55
