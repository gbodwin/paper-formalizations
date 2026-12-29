import Directed.Loop
namespace Directed.Program
open Finset Witness
variable {V K : Type} [LinearOrder V] [Fintype V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {L T ρ F : K} {m h r D : ℕ}

def demands (G : V → V → Prop) [DecidableRel G] (L : K) :=
  let xs := (univ.sort (· ≤ ·) : List V)
  (xs ×ˢ xs).filter fun p => 1 ≤ metric G (fun _ => 1/L) p.1 p.2

def compute (G : V → V → Prop) [DecidableRel G] (L F : K) (m D : ℕ) (coin : Tape) :=
  let S := demands G L
  univ \ loop G S.get (1/L) F D coin m univ (fun _ _ => 1/L) (1/L)

def Transversal (G : V → V → Prop) (L : K) (Y : Finset V) :=
  ∀ a b, (∀ l, Simple G a b l → L ≤ (l.length : K)) →
    ∀ l, Simple G a b l → ∃ x ∈ l, x ∈ Y

theorem compute_spec (G : V → V → Prop) [DecidableRel G] (coin : Tape) (hl : 1 ≤ L)
    (cfg : Settings (Fintype.card V) h r D (1/L) T ρ F)
    (ht : 4^m*(1/L) ≤ T) (hn : (Fintype.card V:K)^3 < ρ^m) :
    let Y := compute G L F m D coin
    Transversal G L Y ∧ (Y.card:K) ≤ m*(8*(D+1:K)*F) := by
  let S := demands G L
  let w : Fin S.length → V → K := fun _ _ => 1/L
  have hj (a b) : (a,b) ∈ S ↔ Far G (fun _ => 1/L) a b := by
    simp [S,demands,-one_div,metric_far (fun _ => cfg.eps.le)]
  have valid : Valid G S.get univ w (1/L) :=
    ⟨fun _ _ => cfg.eps.le,fun _ _ _ => le_rfl,fun j => (hj _ _).mp (List.get_mem _ _)⟩
  have hl' := zero_lt_one.trans_le hl
  have hw : mass univ w < ρ^m := by
    have e : (1:K)/L ≤ 1 := div_le_self zero_le_one hl
    have hs : (S.length:K) ≤ (Fintype.card V:K)^2 := by
      have h : S.length ≤ Fintype.card V ^ 2 := by
        unfold S demands
        refine List.length_filter_le _ _ |>.trans ?_
        simp [sq,List.length_product]
      exact_mod_cast h
    apply lt_of_le_of_lt _ hn
    simp only [mass,w,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
    calc
      _ ≤ (Fintype.card V:K)^2 * (Fintype.card V*1) := by gcongr
      _ = _ := by ring
  obtain ⟨_,hc,ha⟩ := loop_spec cfg coin m valid cfg.eps.le ht hw
  refine ⟨?_,hc⟩
  intro a b hab l hlst
  have he : (a,b) ∈ S := by
    refine (hj _ _).mpr ((far_simple (fun _ => cfg.eps.le)).mpr ?_)
    intro t h
    simp only [sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup h.2.1,mul_one_div]
    exact (one_le_div hl').mpr (hab _ h)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp he
  by_contra! e
  apply ha i
  rw [hi]
  exact hlst.1.can fun x hx => by simpa [compute,S,w] using e x hx
end Directed.Program
