import OnlineReachabilityPreservers.NineFanCut
import OnlineReachabilityPreservers.NineFanSquare

/-! At cutoff nine it suffices to treat systems with grids on most
incidences of every sufficiently large ordered subfamily. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NineFan
open Finset Detour TerminalCut TerminalNine Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p h t : ℕ} {rows part : Family n p} {i R S : Fin p} {v x u y : Fin n}
  {a b : List (Fin p)}

open RowBand
variable {r : ℕ}

def Saturated (rows : Family n p) (t r : ℕ) :=
  ∀ part : Family n p, (∀ i, (part i).Sublist (rows i)) → mass rows ≤ r * mass part →
    r * mass (outside part t) < mass part

def cost (t r : ℕ) := r*r*rate t

theorem reduce (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 9)
    (pos : 0 < t) (h : ¬ Saturated rows t r) :
    ∃ out : Family n p, (∀ i, (out i).Sublist (rows i)) ∧
      mass rows ≤ cost t r * mass out ∧ Sparse out 1 := by
  classical
  unfold Saturated at h
  push Not at h
  obtain ⟨part,sub,large,share⟩ := h
  obtain ⟨out,inside,keep,ok⟩ := extract (fun i => (sub i).nodup (ss i))
    (localOrderAdmissible_of_sublist (half:=true) ss sub free) pos
  refine ⟨out,fun j => (inside j).trans (sub j),?_,ok⟩
  unfold cost
  rw [mul_assoc,mul_assoc]
  exact large.trans (Nat.mul_le_mul_left _ (share.trans (Nat.mul_le_mul_left _ keep)))

theorem degree (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 9)
    (pos : 0 < t) (h : ¬ Saturated rows t r) (hn : 0 < n) (dense : n ≤ mass rows) :
    UpperDegree rows 9 (2184534 * cost t r) := by
  obtain ⟨out,inside,keep,ok⟩ := reduce ss free pos h
  have small : mass out ≤ mass rows := sum_le_sum fun i _ => (inside i).length_le
  apply upper_degree (C:=cost t r * (1 * 262144 * 5)) hn dense _ (by omega)
  intro D hd
  obtain ⟨size,A,clean,fit,sub,nd,valid,one,cap,paid⟩ :=
    TerminalNine.budget (fun j => (inside j).nodup (ss j))
      (localOrderAdmissible_of_sublist (half:=true) ss inside free) ok hd
  refine ⟨size,A,clean,fit,fun j => (sub j).trans (inside j),nd,valid,one,cap,?_⟩
  calc
    n * mass rows ≤ n * (cost t r * mass out) := Nat.mul_le_mul_left _ keep
    _ = cost t r * (n * mass out) := by ring
    _ ≤ cost t r * (1 * 262144 * 5 * (n + 2 * (mass out / D)) *
        (∑ j, (clean j).length)) := Nat.mul_le_mul_left _ paid
    _ ≤ _ := by
      rw [← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.div_le_div_right small)) _))

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 9)
    (hn : 0 < n) (hp : 0 < p) (few : p^3 ≤ n^2) (pos : 0 < t)
    (live : 0 < mass rows) (h : ¬ Saturated rows t r) :
    Clean n p 9 (mass rows) (cost t r * TerminalNine.loss 1) := by
  obtain ⟨part,sub,big,share⟩ := reduce ss free pos h
  have ok := localOrderAdmissible_of_sublist (half := true) ss sub free
  obtain ⟨v,hv,l,hl,out,nd,allowed,lo,hi,caps⟩ := TerminalNine.indexed
    (fun i => (sub i).nodup (ss i)) ok hn hp (by decide : 0 < 1) few
      (Nat.pos_of_mul_pos_left (live.trans_le big)) share
  refine ⟨v,hv,l,hl,out,nd,allowed,?_,hi.trans (sum_le_sum fun i _ => (sub i).length_le),caps⟩
  rw [mul_assoc]
  exact big.trans (Nat.mul_le_mul_left _ lo)

theorem literal (valid : LiteralHalf 9 rows) (hn : 0 < n) (hp : 0 < p)
    (few : p^3 ≤ n^2) (pos : 0 < t) (dense : n ≤ mass rows) (h : ¬ Saturated rows t r) :
    Output n p (mass rows) (18 * (cost t r * TerminalNine.loss 1)) := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=cost t r * TerminalNine.loss 1) rows valid.1
      (fun i => (valid.2.1 i).1) (fun i => (valid.2.1 i).2) valid.2.2 (by decide) hn hp dense
      (fun _ => indexed (fun i => (valid.2.1 i).2) valid.2.2 hn hp few pos (hn.trans_le dense) h)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

end OnlineReachabilityPreservers.NineFan
