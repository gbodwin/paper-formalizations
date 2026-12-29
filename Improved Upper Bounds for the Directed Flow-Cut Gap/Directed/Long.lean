import Directed.Epoch
import Directed.FromNine
namespace Directed.Witness
open Finset
variable {V K : Type} [Fintype V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {L T ρ F : K} {m h r D : ℕ}

theorem long_cut (G : V → V → Prop) (hl : 1 ≤ L)
    (cfg : Settings (Fintype.card V) h r D (1/L) T ρ F)
    (ht : 4^m*(1/L) ≤ T) (hn : (Fintype.card V:K)^3 < ρ^m) :
    ∃ Y : Finset V,
      (∀ a b, (∀ l, Simple G a b l → L ≤ (l.length : K)) →
        ∀ l, Simple G a b l → ∃ x ∈ l, x ∈ Y) ∧
      (Y.card:K) ≤ m*(8*(D+1:K)*F) := by
  classical
  let S := univ.filter fun p : V × V => Far G (fun _ => 1/L) p.1 p.2
  let w : ↥S → V → K := fun _ _ => 1/L
  have valid : Valid G Subtype.val univ w (1/L) :=
    ⟨fun _ _ => cfg.eps.le, fun _ _ _ => le_rfl, fun j => (mem_filter.mp j.property).2⟩
  have hl' := zero_lt_one.trans_le hl
  have hw : mass univ w < ρ^m := by
    have e : (1:K)/L ≤ 1 := div_le_self zero_le_one hl
    have hs : (S.card:K) ≤ (Fintype.card V:K)^2 := by
      exact_mod_cast (show S.card ≤ Fintype.card V ^ 2 by
        simpa only [Fintype.card_prod,sq] using card_le_univ S)
    apply lt_of_le_of_lt _ hn
    simp only [mass,w,sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe]
    calc
      _ ≤ (Fintype.card V:K)^2 * (Fintype.card V*1) := by gcongr
      _ = _ := by ring
  obtain ⟨A,_,hc,ha⟩ := epochs cfg m valid cfg.eps.le ht hw
  refine ⟨univ \ A,?_,hc⟩
  intro a b hab l hlst
  have hj : (a,b) ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, (far_simple (fun _ => cfg.eps.le)).mpr ?_⟩
    intro t h
    simp only [sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup h.2.1,mul_one_div]
    exact (one_le_div hl').mpr (hab _ h)
  by_contra! he
  apply ha ⟨(a,b),hj⟩
  exact hlst.1.can fun x hx => by simpa using he x hx
end Directed.Witness
