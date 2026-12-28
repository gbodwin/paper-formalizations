import Routes
import Hitting
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.Prod

namespace BH.Sample
open Finset
variable {V : Type} [Fintype V]

def rounds (n : ℕ) := 2*(n.log2+1)+1

theorem rounds_large (n : ℕ) : n*n*2 < 2^rounds n := by
  unfold rounds
  have h := Nat.lt_log2_self (n:=n)
  rw [pow_succ, Nat.mul_comm 2 _,pow_mul,pow_two]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_self_lt_mul_self h) (by decide)

theorem hitting (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) (hc : Fintype.card V = n)
    {I : Type} [Fintype I] (F : I → Finset V) (hc' : Fintype.card I ≤ n*n*2) :
    ∃ T : Finset V, T.card*T.card ≤ p ∧
      ∀ i, 2*n*rounds n / p.sqrt + 1 ≤ (F i).card → ∃ x ∈ T, x ∈ F i := by
  classical
  let q := rounds n
  let b := p.sqrt / q
  let l := 2*n*q / p.sqrt + 1
  have hq : 0 < q := Nat.succ_pos _
  have hs : 0 < p.sqrt := Nat.le_sqrt.mpr hp
  have hw : 2*n*q < l*p.sqrt := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _)
  have hb : p.sqrt < (b+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
  by_cases hz : b = 0
  · refine ⟨∅,by simp,?_⟩
    intro i hi
    have hcard := (card_le_univ (F i)).trans hc.le
    change l ≤ _ at hi
    rw [hz] at hb
    have := Nat.mul_le_mul (hi.trans hcard) (show p.sqrt ≤ q by omega)
    exfalso
    linarith [Nat.zero_le (n*q)]
  have hnbl : n ≤ b*l := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*q by omega)
    have h₀ : p.sqrt ≤ 2*b*q := hb.le.trans (Nat.mul_le_mul_right q (by omega))
    linarith only [hw,Nat.mul_le_mul_left l h₀]
  let S := univ.filter fun i => l ≤ (F i).card
  have hsc : S.card < 2^q := lt_of_le_of_lt ((card_le_univ S).trans hc') (rounds_large n)
  have prob := union_count n l b q S.card hn (Nat.pos_of_ne_zero hz) hnbl hsc
  rw [← hc] at prob
  obtain ⟨T,ht,hit⟩ := sample S F l (b*q) (fun _ hi => (mem_filter.mp hi).2) prob
  have size := ht.trans (Nat.div_mul_le_self p.sqrt q)
  exact ⟨T,(Nat.mul_le_mul size size).trans (Nat.sqrt_le _),
    fun i hi => hit i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩

def ExactDirected (G : Network V) (H : Finset (V × V)) (D : ℕ) : Prop :=
  (∀ e ∈ H, ∃ c, MinCost G e.1 e.2 c) ∧
  ∀ u v w, MinCost G u v w → ∃ l, Route (Added G H) u v w l ∧ l.length ≤ D

def hops (n p : ℕ) := 2*(2*n*rounds n / p.sqrt + 1)

theorem theorem3 (G : Network V) (hg : Nonneg G)
    (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) (hc : Fintype.card V = n) :
    ∃ H : Finset (V × V), H.card ≤ p ∧ ExactDirected G H (hops n p) := by
  classical
  have pick (e : V × V) : ∃ l : List V, l.Nodup ∧ ∀ c, MinCost G e.1 e.2 c → Route G e.1 e.2 c l := by
    by_cases a : ∃ c, MinCost G e.1 e.2 c
    · obtain ⟨w,hw⟩ := a
      obtain ⟨l,hl,hd⟩ := choose_simple hg hw
      refine ⟨l,hd,?_⟩
      intro c hc'
      obtain ⟨l',hl'⟩ := hc'.1
      rw [(hc'.2 _ _ hl).antisymm (hw.2 _ _ hl')]
      exact hl
    · exact ⟨[],by simp,fun c h => False.elim (a ⟨c,h⟩)⟩
  let path := fun e => (pick e).choose
  let B := 2*n*rounds n / p.sqrt + 1
  let F : (V × V) × Bool → Finset V := fun i =>
    let l := path i.1
    (if i.2 then l.take B else l.drop (l.length-B)).toFinset
  obtain ⟨T,hs,hit⟩ := hitting n p hn hp hc F (by simp [Fintype.card_prod,hc])
  refine ⟨Valid G T,?_,?_,?_⟩
  · exact (card_filter_le _ _).trans (by rw [card_product]; exact hs)
  · intro e h
    exact (mem_filter.mp h).2
  intro u v w hw
  let l := path (u,v)
  have p₀ : Route G u v w l := (pick (u,v)).choose_spec.2 w hw
  have hd : l.Nodup := (pick (u,v)).choose_spec.1
  change ∃ q : List V, Route (Added G (Valid G T)) u v w q ∧ q.length ≤ 2*B
  by_cases short : l.length ≤ 2*B
  · exact ⟨l,lift _ p₀,short⟩
  have a : B ≤ (l.take B).toFinset.card := by
    rw [List.toFinset_card_of_nodup (hd.sublist (List.take_sublist _ _)),List.length_take]
    omega
  have b : B ≤ (l.drop (l.length-B)).toFinset.card := by
    rw [List.toFinset_card_of_nodup (hd.sublist (List.drop_sublist _ _)),List.length_drop]
    omega
  obtain ⟨x,hx,hx'⟩ := hit ((u,v),true) a
  obtain ⟨y,hy,hy'⟩ := hit ((u,v),false) b
  exact via_sample p₀ hw (by omega) hx hy (List.mem_toFinset.mp hx') (List.mem_toFinset.mp hy')

end BH.Sample
#print axioms BH.Sample.theorem3
