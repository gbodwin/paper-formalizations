import LocalError.Corrected
import LocalError.Uncapped
import LocalError.RealLight
import LocalError.RationalSize
import LocalError
import LocalError.Supplement
import LocalError.RandomAll
import LocalError.Transferred
import LocalError.Draws
import LocalError.LongestFirst
import LocalError.RunDeletion
import LocalError.Charged
import LocalError.EdgeTable
import LocalError.BitAll
import LocalError.FourRun
import LocalError.FourBudget
import LocalError.DemandCharge
import LocalError.TwoOperands
import LocalError.Strict
import LocalError.OrderedRun
import LocalError.OrderedTrace

/- Independent restatement. The check spells out the graph, edge validity,
walk costs, minimum paths, bottleneck, witnesses, demands and comparison sets.
There is no result-specification hypothesis. -/
namespace PaperCheck
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) (w : Sym2 V → ℝ)
variable (positive : ∀ e, 0 < w e)

def covers (P : Finset (V × V)) (H : Finset (Sym2 V)) (c : ℝ) : Prop :=
  (∀ e ∈ H, e ∈ G.edgeSet) ∧
  ∀ z ∈ P, ∀ p : G.Walk z.1 z.2,
    (∀ q : G.Walk z.1 z.2, (p.edges.map w).sum ≤ (q.edges.map w).sum) →
    ∃ q : G.Walk z.1 z.2, (∀ e ∈ q.edges, e ∈ H) ∧
      (q.edges.map w).sum ≤ (p.edges.map w).sum + c * p.edges.toFinset.fold max 0 w

def competitor (T : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ T, e ∈ G.edgeSet) ∧
  ∀ s t : V, ∃ p : G.Walk s t, ∀ e ∈ p.edges, e ∈ T

noncomputable def coeff (ε : ℝ) : ℝ :=
  2 + 27 * ((⌈4 / min 1 (ε/4)⌉₊:ℝ) + 1) / min 1 (ε/4)

include positive
open LocalError.Network
variable (P : Finset (V × V)) (ε : ℝ)

theorem part11 (he : 0 < ε) :
    ∃ H, covers G w P H (2+ε) ∧
      H.card^3 ≤ (2*(3+72*(⌈8/ε⌉₊+1)))^3 * (Fintype.card V)^3 * P.card :=
  theorem11 ⟨G,w,positive⟩ P he

theorem part12 (he : 0 < ε) :
    ∃ H, covers G w P H (6+ε) ∧
      H.card^4 ≤ (2*(3+72*(⌈8/ε⌉₊+1)))^4 * (Fintype.card V)^4 * P.card :=
  theorem12 ⟨G,w,positive⟩ P he

theorem part13 :
    ∃ H, covers G w P H 2 ∧ H.card^3 ≤ 16^3 * (Fintype.card V)^3 * P.card :=
  theorem13 ⟨G,w,positive⟩ P

theorem part14 :
    ∃ H, covers G w P H 4 ∧ H.card^7 ≤ 169887768^7 * (Fintype.card V)^7 * P.card^2 :=
  theorem14 ⟨G,w,positive⟩ P

theorem part15 :
    ∃ H, covers G w univ H 4 ∧
      H.card^5 ≤ (84943884*((Fintype.card V^2).log2+1))^5 * (Fintype.card V)^7 :=
  theorem15 ⟨G,w,positive⟩

theorem random13 :
    ∃ H, covers G w P H 2 ∧ H.card^3 ≤ 36872^3 * (Fintype.card V)^3 * P.card :=
  sampled13 ⟨G,w,positive⟩ P

theorem random14 :
    ∃ H, covers G w P H 4 ∧ H.card^7 ≤ 2717982744^7 * (Fintype.card V)^7 * P.card^2 :=
  sampled14 ⟨G,w,positive⟩ P

theorem random15 :
    ∃ H, covers G w univ H 4 ∧
      H.card^5 ≤ (1358991372*((Fintype.card V^2).log2+1))^5 * (Fintype.card V)^7 :=
  sampled15 ⟨G,w,positive⟩

theorem printed13 :
    ∃ H, covers G w P H 2 ∧ H.card^3 ≤ 12800^3 * (Fintype.card V)^3 * P.card :=
  originalRate13 ⟨G,w,positive⟩ P

theorem printed14 :
    ∃ H, covers G w P H 4 ∧ H.card^7 ≤ 489600^7 * (Fintype.card V)^7 * P.card^2 :=
  originalRate14 ⟨G,w,positive⟩ P

theorem printed15 :
    ∃ H, covers G w univ H 4 ∧
      H.card^5 ≤ (244800*((Fintype.card V^2).log2+1))^5 * (Fintype.card V)^7 :=
  originalRate15 ⟨G,w,positive⟩

variable [Nonempty V] (connected : ∀ s t : V, Nonempty (G.Walk s t))
include connected

theorem part21 (he : 0 < ε) :
    ∃ K, covers G w univ K ε ∧ ∀ T, competitor G T →
      (∑ e ∈ K, w e) ≤ coeff ε * Fintype.card V * ∑ e ∈ T, w e := by
  obtain ⟨K,h,hK⟩ := theorem21 (N := ⟨G,w,positive⟩) connected he
  exact ⟨K,h,fun T ht => hK T ht.1 ht.2⟩

theorem part22 (he : 0 < ε) :
    ∃ K, covers G w univ K (4+ε) ∧ ∀ T, competitor G T →
      (∑ e ∈ K, w e)^3 ≤ (4*coeff ε)^3 * (Fintype.card V:ℝ)^2 * (∑ e ∈ T, w e)^3 := by
  obtain ⟨K,h,hK⟩ := budgetTheorem22 (N := ⟨G,w,positive⟩) connected he
  exact ⟨K,h,fun T ht => hK T ht.1 ht.2⟩

end PaperCheck

#print axioms PaperCheck.part11
#print axioms PaperCheck.part12
#print axioms PaperCheck.part13
#print axioms PaperCheck.part14
#print axioms PaperCheck.part15
#print axioms PaperCheck.part21
#print axioms PaperCheck.part22
#print axioms PaperCheck.random13
#print axioms PaperCheck.random14
#print axioms PaperCheck.random15
#print axioms PaperCheck.printed13
#print axioms PaperCheck.printed14
#print axioms PaperCheck.printed15

namespace ProbCheck
open Finset LocalError.Bernoulli
variable {V : Type} [Fintype V] [DecidableEq V]

theorem single {t : ℕ} (B : Finset (Fin t)) (A : Finset V)
    (ht : 0 < t) (hn : 0 < Fintype.card V) (ha : t ≤ A.card*B.card) :
    let R := fun f : V → Fin t => univ.filter (fun v => f v ∈ B)
    let S := univ.filter (fun f => (R f).card ≤ Fintype.card V*B.card/t)
    S.card ≤ 5*(S.filter fun f => ∃ v ∈ A, f v ∈ B).card := by
  intro R S
  have h : hits S B A = S.filter (fun f => ∃ v ∈ A, f v ∈ B) := by
    ext f
    simp [hits,not_disjoint_iff,roots]
  rw [← h]
  exact meanSingle B A ht hn ha

theorem joint {t : ℕ} (B : Finset (Fin t)) (A C : Finset V)
    (ht : 0 < t) (hn : 0 < Fintype.card V)
    (ha : t ≤ 2*(A.card*B.card)) (hc : t ≤ 2*(C.card*B.card))
    (hcap : 2*t ≤ Fintype.card V*B.card) :
    let R := fun f : V → Fin t => univ.filter (fun v => f v ∈ B)
    let S := univ.filter (fun f => (R f).card ≤ Fintype.card V*B.card/t)
    S.card ≤ 81*(S.filter fun f => (∃ v ∈ A, f v ∈ B) ∧ (∃ w ∈ C, f w ∈ B)).card := by
  intro R S
  have h : hits (hits S B A) B C =
      S.filter (fun f => (∃ v ∈ A, f v ∈ B) ∧ (∃ w ∈ C, f w ∈ B)) := by
    ext f
    simp [hits,not_disjoint_iff,roots,and_assoc]
  rw [← h]
  exact meanBoth B A C ht hn ha hc hcap
end ProbCheck
#print axioms ProbCheck.single
#print axioms ProbCheck.joint

namespace ImplementationCheck
open LocalError LocalError.Network LocalError.Bernoulli Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V]

theorem sample (vs : List V) (hd : vs.Nodup) (hu : vs.toFinset = univ)
    (t k j : ℕ) (ht : 0 < t) (hn : 0 < Fintype.card V) :
    let n := vs.length
    (∑ f : Fin j → V → Fin t,
      let o := sampleTape vs k f
      3 + 2*o.tests + o.insertions + o.attempts) ≤
      (3 + (3*n+1)*(n*min k t + t))*(t^n)^j :=
  totalWork vs hd hu ht hn k j

variable (G : SimpleGraph V) (w : Sym2 V → ℝ) (positive : ∀ e, 0 < w e)
include positive

theorem select {s t : V} (p : G.Walk s t)
    (T H : Finset (Sym2 V)) (ht : PaperCheck.competitor G T)
    (hu : ∀ e ∈ T, w e ≤ 1) (inc : T ⊆ H) (a : ℚ) (ha : 0 < a) (ha' : a ≤ 1)
    (hs : ∀ q : G.Walk s t, (p.edges.map w).sum ≤ (q.edges.map w).sum)
    (hw : ∀ e ∈ p.edges, w e ≤ (Fintype.card V : ℝ))
    (read : Sym2 V → ℚ) (hc : ∀ e ∈ p.edges, (read e : ℝ) = w e) :
    let o := Scan.run read (fun e => decide (e ∉ H)) a p.edges
    let J := o.chosen.toFinset
    let D := (p.edges.filter fun e => decide (e ∉ H)).toFinset
    o.chosen.Nodup ∧ J ⊆ D ∧
      3*p.edges.length + o.maxima + 2*o.chosen.length + 3*o.distances ≤
        2*Fintype.card V^2 + 4*Fintype.card V ∧
      (∑ e ∈ D, w e) ≤ (1+4*(a:ℝ))*(∑ e ∈ J, w e) := by
  obtain ⟨hd,hj,_,_,_,hb,hm,_⟩ := executeDeletion (N := ⟨G,w,positive⟩)
    (p := p) ⟨ht.2,hu⟩ inc ha ha' le_rfl hs hw read _ hc (fun _ _ => rfl)
  exact ⟨hd,hj,hb,hm⟩

theorem graph (vs : List V) (hd : vs.Nodup) (hu : vs.toFinset = univ)
    (r j : ℕ) (hr : 0 < r) (hl : r^2 ≤ Fintype.card V) (he : Fintype.card V ≤ r^5)
    (hj : (Fintype.card V)^2 < 128^j) :
    let n := Fintype.card V
    ∃ (K : Finset V → Finset V → Finset (Sym2 V)) (f : Stack V (r^2) j),
      let H := univ.biUnion fun i => univ.biUnion fun l =>
        let a := sampleTape vs (6*r^2) (f i l).1
        let b := sampleTape vs 6 (f i l).2
        if a.label.isSome && b.label.isSome then K a.chosen.toFinset b.chosen.toFinset else ∅
      PaperCheck.covers G w univ H 4 ∧ H.card ≤ j*(244800*(n*r^2)) ∧
      (∑ i, ∑ l, (operations (sampleTape vs (6*r^2) (f i l).1) +
        operations (sampleTape vs 6 (f i l).2))) ≤ j*(1600*(6 + (3*n+1)*(4*(n*n+n)))) :=
  chargedAll ⟨G,w,positive⟩ vs hd hu r j hr hl he hj
end ImplementationCheck
#print axioms ImplementationCheck.sample
#print axioms ImplementationCheck.select
#print axioms ImplementationCheck.graph

namespace RationalCheck
open LocalError SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V]

theorem allTies (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℚ)
    (positive : ∀ e, 0 < w e) (vs : List V) (all : ∀ v, v ∈ vs) (P : Finset (V × V)) :
    let H := LocalError.Ordered.build G vs w P
    PaperCheck.covers G (fun e => (w e : ℝ)) P H 2 ∧
      H.card^3 ≤ 16^3 * (Fintype.card V)^3 * P.card := by
  let N : Network V := ⟨G,fun e => (w e : ℝ),fun e => by exact_mod_cast positive e⟩
  let _ : DecidableRel N.G.Adj := inferInstanceAs (DecidableRel G.Adj)
  exact LocalError.Ordered.build_spec (N := N) (w := w) all (fun _ => rfl) P

theorem table {n : ℕ} (L : LocalError.Ordered.Table n)
    (unique : (L.map Prod.fst).Nodup) (valid : ∀ r ∈ L, 0 < r.2 ∧ ¬r.1.IsDiag)
    (P : Finset (Fin n × Fin n)) :
    ∃ H, LocalError.Ordered.run L P = some H ∧
      (∀ r ∈ L, LocalError.Ordered.weight L r.1 = r.2) ∧
      (∀ e ∈ H, e ∈ L.map Prod.fst) ∧
      PaperCheck.covers (LocalError.Ordered.graph L)
        (fun e => (LocalError.Ordered.weight L e : ℝ)) P H 2 ∧
      H.card^3 ≤ 16^3 * n^3 * P.card := by
  have hc : LocalError.Ordered.clean L = true := by
    simp only [LocalError.Ordered.clean,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨unique,valid⟩
  obtain ⟨H,he,hs,hn⟩ := LocalError.Ordered.run_spec L hc P
  refine ⟨H,he,LocalError.Ordered.entry L hc,?_,hs,hn⟩
  intro e hm
  replace hm := hs.1 e hm
  induction e using Sym2.ind with
  | _ x y =>
    change (LocalError.Ordered.graph L).Adj x y at hm
    exact List.mem_toFinset.mp ((fromEdgeSet_adj _).mp hm).1

theorem exactBits (n t j k q : ℕ) (ht : 0 < t) :
    let m := (t^n)^j
    let b := Bits.width m
    let S := (univ : Finset (Fin q → Fin b → Fin 2))
    (S.filter (fun f => (Bits.sample n t j k f).answer.isNone)).card = (2^b-m)^q ∧
      (∑ f ∈ S, (Bits.sample n t j k f).bits) ≤ 2*(Bits.width t*n*j)*S.card := by
  intro m b S
  have he : (S.filter (fun f => (Bits.sample n t j k f).answer.isNone)) =
      Bits.exhausted (Bits.tapeCode n t j) q := by
    ext f
    rw [mem_filter]
    simp only [S,mem_univ,true_and,Option.isNone_iff_eq_none]
    exact (Bits.sample_spec k f).2.1
  rw [he,Bits.timeout_count]
  exact ⟨rfl,by unfold S; rw [card_univ]; exact Bits.mean_bits ht n j q k⟩

end RationalCheck
#print axioms RationalCheck.allTies
#print axioms RationalCheck.table
#print axioms RationalCheck.exactBits

namespace FourCheck
open LocalError Finset SimpleGraph
variable {n : ℕ}

theorem bridge (L : LocalError.Ordered.Table n) (hc : LocalError.Ordered.clean L = true)
    (H : Finset (Sym2 (Fin n))) (s t : Fin n) (k : ℕ) :
    let G := LocalError.Ordered.graph L
    let w := LocalError.Ordered.weight L
    let T := DP.table G (List.finRange n) w H t k
    let E := DP.extra H k T s
    E.card ≤ k ∧
      ∀ p : G.Walk s t, (p.edges.filter fun e => decide (e ∉ H)).length ≤ k →
        ∃ r : G.Walk s t, (∀ e ∈ r.edges, e ∈ H ∪ E) ∧
          (r.edges.map (fun e => (w e : ℝ))).sum ≤ (p.edges.map (fun e => (w e : ℝ))).sum := by
  let _ : DecidableRel (LocalError.Ordered.model L hc).G.Adj := inferInstanceAs (DecidableRel (LocalError.Ordered.graph L).Adj)
  exact (DP.extra_spec (N := LocalError.Ordered.model L hc) (w := LocalError.Ordered.weight L) List.mem_finRange
    (fun _ => rfl) H k s t).2

theorem supplied (L : LocalError.Ordered.Table n) (hn : 0 < n)
    (unique : (L.map Prod.fst).Nodup) (valid : ∀ r ∈ L, 0 < r.2 ∧ ¬r.1.IsDiag)
    (P : Finset (Fin n × Fin n)) (j q : ℕ) :
    let b := Bits.width (Bits.stackSize n ((DP.fifth n)^2) j)
    ∃ D : Finset (Fin q → Fin b → Fin 2),
      (2^q*128^j)*D.card ≤ (128^j+2^q*P.card)*(2^b)^q ∧
      ∀ f, ∃ o, DP.run L j q f = some o ∧ o.bits ≤ b*q ∧
        o.result.edges.card ≤ j*(244800*(n*(DP.fifth n)^2)) ∧
        (∀ e ∈ o.result.edges, e ∈ L.map Prod.fst) ∧
        (f ∉ D → PaperCheck.covers (LocalError.Ordered.graph L)
          (fun e => (LocalError.Ordered.weight L e : ℝ)) P o.result.edges 4) := by
  intro b
  have hc : LocalError.Ordered.clean L = true := by
    simp only [LocalError.Ordered.clean,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨unique,valid⟩
  obtain ⟨D,hD,h⟩ := DP.run_spec L hc hn P j q
  refine ⟨D,?_,?_⟩
  · have hh : Fintype.card (DP.Input n j q) = (2^b)^q := by
      simp only [DP.Input,Bits.Supply,Bits.Word,Fintype.card_fun,Fintype.card_fin,b]
    rw [hh] at hD
    exact hD
  intro f
  obtain ⟨o,ho,⟨hw,he,_,_⟩,hv,hs,_,hg⟩ := h f
  refine ⟨o,ho,he.le.trans (Nat.mul_le_mul_left _ hw),hs,?_,hg⟩
  intro e hm
  have hh := hv e hm
  induction e using Sym2.ind with
  | _ x y =>
    change (LocalError.Ordered.graph L).Adj x y at hh
    exact List.mem_toFinset.mp ((fromEdgeSet_adj _).mp hh).1

theorem simultaneous (L : LocalError.Ordered.Table n)
    (hc : LocalError.Ordered.clean L = true) (hn : 0 < n) (p : ℕ) :
    let j := (n^2).log2+1+(p+1)
    ∃ D : Finset (DP.Packed n j (p+1)), 2^p * D.card ≤ Fintype.card (DP.Packed n j (p+1)) ∧
      ∀ f, ∃ o, DP.packed L j (p+1) f = some o ∧
        o.result.edges.card^5 ≤ (979200*j)^5*n^7 ∧
        (f ∉ D → PaperCheck.covers (LocalError.Ordered.graph L)
          (fun e => (LocalError.Ordered.weight L e : ℝ)) univ o.result.edges 4) := by
  obtain ⟨D,hD,h⟩ := DP.allPairs L hc hn p
  refine ⟨D,hD,?_⟩
  intro f
  obtain ⟨o,ho,_,_,_,_,hs,hg⟩ := h f
  exact ⟨o,ho,hs,hg⟩
end FourCheck
#print axioms FourCheck.bridge
#print axioms FourCheck.supplied
#print axioms FourCheck.simultaneous

namespace DemandCheck
open LocalError SimpleGraph Finset
theorem demandGraph {n : ℕ} (L : LocalError.Ordered.Table n)
    (unique : (L.map Prod.fst).Nodup) (valid : ∀ r ∈ L, 0 < r.2 ∧ ¬r.1.IsDiag)
    (P : Finset (Fin n × Fin n)) :
    ∃ o, LocalError.Pairwise.run L P = some o ∧
      (∀ r ∈ L, LocalError.Ordered.weight L r.1 = r.2) ∧
      (∀ e ∈ o.edges, e ∈ L.map Prod.fst) ∧
      PaperCheck.covers (LocalError.Ordered.graph L)
        (fun e => (LocalError.Ordered.weight L e : ℝ)) P o.edges 4 ∧
      o.edges.card^7 ≤ 169887768^7 * n^7 * P.card^2 ∧
      o.slots ≤ (P.card.log2+1) *
        ((P.card+n)*((n-1)*(n*(0+1)*n)) + n*((n-1)*(n*(n+1)*n))) := by
  have hc : LocalError.Ordered.clean L = true := by
    simp only [LocalError.Ordered.clean,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨unique,valid⟩
  obtain ⟨H,he,hs,hn⟩ := LocalError.Pairwise.run_spec L hc P
  refine ⟨H,he,LocalError.Ordered.entry L hc,?_,hs,hn⟩
  intro e hm
  replace hm := hs.1 e hm
  induction e using Sym2.ind with
  | _ x y =>
    change (LocalError.Ordered.graph L).Adj x y at hm
    exact List.mem_toFinset.mp ((fromEdgeSet_adj _).mp hm).1


theorem sharpTie {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℚ) (positive : ∀ e, 0 < w e) (s t : Fin n)
    (p : G.Walk s t) (hp : LocalError.Pairwise.route G (List.finRange n) w s t = some p) :
    ∀ q : G.Walk s t, (p.edges.map w).sum ≤ (q.edges.map w).sum ∧
      ((q.edges.map w).sum = (p.edges.map w).sum →
        p.edges.toFinset.fold max 0 w ≤ q.edges.toFinset.fold max 0 w) := by
  let N : Network (Fin n) := ⟨G,fun e => (w e : ℝ),fun e => by exact_mod_cast positive e⟩
  let _ : DecidableRel N.G.Adj := inferInstanceAs (DecidableRel G.Adj)
  have hw : ∀ e, (w e : ℝ) = N.w e := fun _ => rfl
  obtain ⟨hs,hb⟩ := LocalError.Pairwise.route_spec (N := N) List.mem_finRange hw hp
  intro q
  have hc := hs q
  rw [← Ordered.price_cast hw,← Ordered.price_cast hw] at hc
  have hx : Ordered.price w p ≤ Ordered.price w q := by exact_mod_cast hc
  refine ⟨hx,?_⟩
  intro he
  have hq : N.Short q := by
    intro a
    apply le_trans _ (hs a)
    rw [← Ordered.price_cast hw,← Ordered.price_cast hw]
    simp [Ordered.price,he]
  have ht := hb q hq
  rw [← Ordered.top_cast hw,← Ordered.top_cast hw] at ht
  simpa [Ordered.top] using ht

end DemandCheck
#print axioms DemandCheck.demandGraph
#print axioms DemandCheck.sharpTie

namespace TwoCheck
open LocalError SimpleGraph Finset Ordered

theorem output {n : ℕ} (L : Table n)
    (unique : (L.map Prod.fst).Nodup) (valid : ∀ r ∈ L, 0 < r.2 ∧ ¬r.1.IsDiag)
    (P : Finset (Fin n × Fin n)) :
    ∃ o, TwoDP.run L P = some o ∧
      (∀ r ∈ L, weight L r.1 = r.2) ∧
      (∀ e ∈ o.edges, e ∈ L.map Prod.fst) ∧
      PaperCheck.covers (graph L) (fun e => (weight L e : ℝ)) P o.edges 2 ∧
      o.edges.card^3 ≤ 16^3 * n^3 * P.card ∧
      o.targets = P.image Prod.snd ∧
      o.bill.tests ≤ (o.targets.card+o.centers.card)*((n-1)*(n*n)) ∧
      o.bill.terms ≤ 2*(n-1)*o.bill.tests ∧
      o.bill.tests ≤ 2*n*((n-1)*(n*n)) := by
  have hc : clean L = true := by
    simp only [clean,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨unique,valid⟩
  obtain ⟨o,he,hw,hs,hn,ht,_,hb,hc'⟩ := TwoDP.run_spec L hc P
  refine ⟨o,he,hw,?_,hs,hn,ht,by simpa [TwoDP.volume,DP.scans] using hb.1,hb.2,hb.1.trans hc'⟩
  intro e hm
  replace hm := hs.1 e hm
  induction e using Sym2.ind with
  | _ x y =>
    change (graph L).Adj x y at hm
    exact List.mem_toFinset.mp ((fromEdgeSet_adj _).mp hm).1

theorem sameKeys {n : ℕ} (L : Table n) (hc : clean L = true) (s t : Fin n) :
    let vs := List.finRange n
    let w := weight L
    let key := fun p : (graph L).Walk s t => toLex ((p.edges.map w).sum,p.edges.toFinset.fold max 0 w)
    let hop := fun p : (graph L).Walk s t => toLex ((p.edges.map w).sum,p.length)
    (LocalError.Pairwise.route (graph L) vs w s t).map key =
      (optimum vs w (Ordered.top w : (graph L).Walk s t → ℚ)).map key ∧
    (TwoDP.Hop (graph L) vs w s t).map hop =
      (optimum vs w (Walk.length : (graph L).Walk s t → ℕ)).map hop := by
  let _ : DecidableRel (model L hc).G.Adj := inferInstanceAs (DecidableRel (graph L).Adj)
  exact ⟨TwoDP.agree_peak (N := model L hc) (w := weight L) List.mem_finRange (fun _ => rfl) s t,
    TwoDP.agree_hop (N := model L hc) (w := weight L) List.mem_finRange (fun _ => rfl) s t⟩

theorem bitBound {n b : ℕ} (L : Table n)
    (hw : ∀ x ∈ L, 0 ≤ x.2.num ∧ x.2.num ≤ (2:ℤ)^b ∧ (x.2.den : ℤ) ≤ 2^b)
    (h : ℕ) (hh : h+1 ≤ n-1) (s t : Fin n) (p : (graph L).Walk s t)
    (hp : TwoDP.offered L h s t p) (l : List ℚ)
    (hs : l.Sublist (p.edges.map (weight L))) :
    0 ≤ l.sum.num ∧ l.sum.num ≤ (2:ℤ)^((b+1)*(n-1)) ∧
      (l.sum.den : ℤ) ≤ 2^((b+1)*(n-1)) :=
  TwoDP.operand_size hw hh hp (.inr ⟨l,hs,rfl⟩)
end TwoCheck
#print axioms TwoCheck.output
#print axioms TwoCheck.sameKeys
#print axioms TwoCheck.bitBound

namespace ContextCheck
open LocalError PaperCheck Finset SimpleGraph

theorem exactDistances {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (pos : ∀ e, 0 < w e) (h : ∀ x y, Nonempty (G.Walk x y)) :
    ∃ H, covers G w univ H 0 ∧
      (∀ x y (p : G.Walk x y),
        (∀ q : G.Walk x y, (p.edges.map w).sum ≤ (q.edges.map w).sum) →
        ∀ e ∈ p.edges, e ∈ H) ∧
      ∀ T, competitor G T →
        (∑ e ∈ H, w e) ≤ ((Fintype.card V).choose 2 : ℝ) * ∑ e ∈ T, w e := by
  obtain ⟨H,hH,hu,hc⟩ := Network.exactPreserver (N := ⟨G,w,pos⟩) h
  exact ⟨H,hH,fun _ _ => hu,fun T ht => hc T ht.1 ht.2⟩

theorem poorLightness (m d : ℕ) (hd : 4 ≤ d) (hu : d ≤ m+1) :
    let N := BadLight.net m
    let n := (Fintype.card (Bool × Fin (m+1)) : ℝ)
    ∃ T, competitor N.G T ∧ (∑ e ∈ T, N.w e) = 2*n-2 ∧
      (∀ K, competitor N.G K → (∑ e ∈ T, N.w e) ≤ ∑ e ∈ K, N.w e) ∧
      (∃ H, N.Valid H ∧ N.Light d H) ∧
      ∀ H K : Finset (Sym2 (Bool × Fin (m+1))),
        (∀ x y, N.G.Adj x y → s(x,y) ∉ H →
          ∃ A : Finset (Bool × Fin (m+1)), d ≤ A.card ∧
            ∀ u ∈ A, N.G.Adj x u ∧ s(x,u) ∈ H ∧ N.w s(x,u) ≤ N.w s(x,y)) →
        H ⊆ K → n*d*(∑ e ∈ T, N.w e) ≤ 8*∑ e ∈ K, N.w e := by
  obtain ⟨hv,hc,he,hm,hex,h⟩ := BadLight.poor m d hd hu
  exact ⟨BadLight.span m,⟨hv,hc⟩,he,fun K hk => hm K hk.2,hex,h⟩

theorem unitComplete {V : Type} [Fintype V] [DecidableEq V] (r : V)
    (h : 3 ≤ Fintype.card V) (ε : ℝ) :
    let G : SimpleGraph V := ⊤
    ∃ T, competitor G T ∧ (∀ K, competitor G K → T.card ≤ K.card) ∧
      0 < T.card ∧ 2*G.edgeFinset.card = Fintype.card V*T.card ∧
      ((∃ H, covers G (fun _ => 1) univ H ε ∧ H ⊂ G.edgeFinset) ↔ 1 ≤ ε) := by
  obtain ⟨hv,hc,hm,hp,he,hh⟩ := Clique.boundary r h ε
  simp only [Clique.unit_w] at hm hp he
  refine ⟨Clique.star r,⟨hv,hc⟩,?_,?_,?_,hh⟩
  · intro K hk
    exact_mod_cast hm K hk.2
  · exact_mod_cast hp
  · exact_mod_cast he

open Examples

theorem unbounded (K : ℝ) (hk : 0 ≤ K) :
    ∃ N : Network (Fin 3), (∀ e ∈ N.G.edgeSet, N.w e ≤ 1) ∧
      (∃ e ∈ N.G.edgeSet, N.w e = 1) ∧ N.Additive univ cut 2 ∧
      ∃ p : N.G.Walk 1 2, N.Short p ∧
        ∀ q : N.G.Walk 1 2, Network.Uses cut q → K*N.cost p < N.cost q := by
  obtain ⟨N,hu,he,ha,p,hp,hn⟩ := globalGap K hk
  exact ⟨N,hu,he,ha,p,hp,fun q hq => lt_of_not_ge fun h => hn ⟨q,hq,h⟩⟩

theorem drop (δ : ℝ) (h : 0 < δ) (h' : δ < 2) :
    ∃ N : Network (Fin 3), ∃ H, N.Valid H ∧
      ∃ p q : N.G.Walk 1 2, N.Short p ∧ Network.Uses H q ∧
      (∀ w : N.G.Walk 1 2, Network.Uses H w → N.cost q ≤ N.cost w) ∧
      N.cost q - N.cost p = δ := by
  let N := triangle (2-δ) (sub_pos.mpr h')
  obtain ⟨hv,hp,he,⟨q,hq,hc⟩,hl⟩ := tiny δ h h'
  refine ⟨N,cut,hv,chord _,q,hp,hq,fun w hw => hc.trans (hl w hw),?_⟩
  unfold N
  rw [le_antisymm hc (hl q hq),he]
  ring

theorem strict :
    ∃ N : Network (Fin 4), ∃ H, N.Valid H ∧
      (∀ x y (p : N.G.Walk x y), ∃ q : N.G.Walk x y, Network.Uses H q ∧
        N.cost q ≤ 3/2*N.cost p) ∧ ¬ covers N.G N.w univ H (1/2) := by
  obtain ⟨hv,hs,_,_,_,hh⟩ := strictStretch
  exact ⟨four,Clique.star 0,hv,hs,hh⟩
end ContextCheck
#print axioms ContextCheck.exactDistances
#print axioms ContextCheck.poorLightness
#print axioms ContextCheck.unitComplete
#print axioms ContextCheck.unbounded
#print axioms ContextCheck.drop
#print axioms ContextCheck.strict

namespace PhaseCheck
open LocalError SimpleGraph Finset Ordered

theorem add2 {n : ℕ} (L : Table n)
    (unique : (L.map Prod.fst).Nodup) (valid : ∀ r ∈ L, 0 < r.2 ∧ ¬r.1.IsDiag)
    (P : Finset (Fin n × Fin n)) (ε : ℚ) (he : 0 < ε) :
    ∃ b, Finish.run L P false ε = some b ∧ (∀ r ∈ L, weight L r.1 = r.2) ∧
      PaperCheck.covers (graph L) (fun e => (weight L e : ℝ)) P b.output.edges (2+(ε:ℝ)) ∧
      b.output.edges.card^3 ≤ (2*(3+72*(⌈8/(ε:ℝ)⌉₊+1)))^3 * n^3 * P.card ∧
      b.output.visits = P.card ∧ b.output.adds ≤ P.card ∧
      2*b.output.select = P.card*(P.card+1) ∧ b.output.slots = 2*P.card*((n-1)*(n*n)) ∧
      b.probes ≤ n*(n+2*P.card*n) ∧
      Finish.schedule n P.card L.length b ≤ Finish.allowance n P.card L.length := by
  have hc : clean L = true := by
    simp only [clean,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨unique,valid⟩
  obtain ⟨b,ha,hw,hs,hb,⟨hv,hf,hj,hk⟩,hp,hm,_⟩ := Finish.run_spec L P false ε hc he
  refine ⟨b,ha,hw,?_,hb,hv,hf,hj,by simpa [DP.scans] using hk,hp,hm⟩
  change PaperCheck.covers (graph L) (fun e => (weight L e : ℝ)) P b.output.edges
    ((Finish.base false : ℝ)+(ε:ℝ)) at hs
  simpa [Finish.base] using hs

theorem add6 {n : ℕ} (L : Table n)
    (unique : (L.map Prod.fst).Nodup) (valid : ∀ r ∈ L, 0 < r.2 ∧ ¬r.1.IsDiag)
    (P : Finset (Fin n × Fin n)) (ε : ℚ) (he : 0 < ε) :
    ∃ b, Finish.run L P true ε = some b ∧ (∀ r ∈ L, weight L r.1 = r.2) ∧
      PaperCheck.covers (graph L) (fun e => (weight L e : ℝ)) P b.output.edges (6+(ε:ℝ)) ∧
      b.output.edges.card^4 ≤ (2*(3+72*(⌈8/(ε:ℝ)⌉₊+1)))^4 * n^4 * P.card ∧
      b.output.visits = P.card ∧ b.output.adds ≤ P.card ∧
      2*b.output.select = P.card*(P.card+1) ∧ b.output.slots = 2*P.card*((n-1)*(n*n)) ∧
      b.probes ≤ n*(n+2*P.card*n) ∧
      Finish.schedule n P.card L.length b ≤ Finish.allowance n P.card L.length := by
  have hc : clean L = true := by
    simp only [clean,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨unique,valid⟩
  obtain ⟨b,ha,hw,hs,hb,⟨hv,hf,hj,hk⟩,hp,hm,_⟩ := Finish.run_spec L P true ε hc he
  refine ⟨b,ha,hw,?_,hb,hv,hf,hj,by simpa [DP.scans] using hk,hp,hm⟩
  change PaperCheck.covers (graph L) (fun e => (weight L e : ℝ)) P b.output.edges
    ((Finish.base true : ℝ)+(ε:ℝ)) at hs
  simpa [Finish.base] using hs

end PhaseCheck
#print axioms PhaseCheck.add2
#print axioms PhaseCheck.add6

namespace CostCheck
open LocalError SimpleGraph Finset Ordered
variable {n : ℕ} (L : Table n) (x : Fin n) (ε : ℚ)
  (h : clean L = true) (he : 0 < ε) (conn : ∀ u v, Nonempty ((graph L).Walk u v))

include h he conn

theorem tree (m : Bool) :
    ∃ o, Lamp.run L x m ε = some o ∧ PaperCheck.competitor (graph L) o.tree ∧
      o.tree.card ≤ n-1 ∧ o.treeScans ≤ (n-1)*(2*n^2) ∧
      ∀ T, PaperCheck.competitor (graph L) T →
        (∑ e ∈ o.tree, (weight L e : ℝ)) ≤ ∑ e ∈ T, (weight L e : ℝ) := by
  obtain ⟨o,ho,_,⟨hv,ht,hmin⟩,_,hc,hb,_⟩ := Lamp.run_spec L x m ε h he conn
  exact ⟨o,ho,⟨hv,ht⟩,hc,hb,fun T t => hmin T t.2⟩

theorem light21 :
    ∃ o, Lamp.run L x false ε = some o ∧ (∀ r ∈ L, weight L r.1 = r.2) ∧
      PaperCheck.covers (graph L) (fun e => (weight L e : ℝ)) univ o.edges ((ε:ℝ)) ∧
      o.history.result.output.slots = 2*(n*n)*((n-1)*(n*n)) ∧
      Lamp.cost n L.length o ≤ Lamp.ceiling n L.length ∧
      ∀ T, PaperCheck.competitor (graph L) T →
        (∑ e ∈ o.edges, (weight L e : ℝ)) ≤ (2 + 27*((4:ℝ)+1)/min 1 ((ε:ℝ)/4)) * n * (∑ e ∈ T, (weight L e : ℝ)) := by
  obtain ⟨o,ho,hw,_,hs,_,_,_,hm,hb⟩ := Lamp.run_spec L x false ε h he conn
  simp only [Lamp.Bound,Bool.false_eq_true,↓reduceIte,Fintype.card_fin] at hs
  exact ⟨o,ho,hw,hs.1,by simpa [DP.scans] using hm.2.1.2.2.2,hb,fun T ht => hs.2 T ht.1 ht.2⟩

theorem light22 :
    ∃ o, Lamp.run L x true ε = some o ∧ (∀ r ∈ L, weight L r.1 = r.2) ∧
      PaperCheck.covers (graph L) (fun e => (weight L e : ℝ)) univ o.edges (4+(ε:ℝ)) ∧
      o.history.result.output.slots = 2*(n*n)*((n-1)*(n*n)) ∧
      Lamp.cost n L.length o ≤ Lamp.ceiling n L.length ∧
      ∀ T, PaperCheck.competitor (graph L) T →
        (∑ e ∈ o.edges, (weight L e : ℝ))^3 ≤ (4*PaperCheck.coeff ε)^3 * (n:ℝ)^2 * (∑ e ∈ T, (weight L e : ℝ))^3 := by
  obtain ⟨o,ho,hw,_,hs,_,_,_,hm,hb⟩ := Lamp.run_spec L x true ε h he conn
  simp only [Lamp.Bound,↓reduceIte,Fintype.card_fin] at hs
  exact ⟨o,ho,hw,hs.1,by simpa [DP.scans] using hm.2.1.2.2.2,hb,fun T ht => hs.2 T ht.1 ht.2⟩

omit he conn in
theorem allPairs (hn : 0 < n) (p : ℕ) :
    let j := (n^2).log2+1+(p+1)
    ∃ D : Finset (DP.Packed n j (p+1)), 2^p*D.card ≤ Fintype.card (DP.Packed n j (p+1)) ∧
      ∀ f : DP.Packed n j (p+1), ∃ o, DP.packed L j (p+1) f = some o ∧
        (∀ e ∈ o.result.edges, e ∈ (graph L).edgeSet) ∧
        o.result.edges.card^5 ≤ (979200*j)^5*n^7 ∧
        (f ∉ D → PaperCheck.covers (graph L) (fun e => (weight L e : ℝ)) univ o.result.edges 4) ∧
        o.bits ≤ Meter.wordBits n p*(p+1) ∧
        (Meter.packedBill L j (p+1) f).tests ≤ o.result.slots ∧
        (Meter.packedBill L j (p+1) f).terms ≤ 2*(n-1)*(Meter.packedBill L j (p+1) f).tests ∧
        Meter.charge L p o (Meter.packedBill L j (p+1) f) ≤ Meter.allowance n L.length p := by
  obtain ⟨D,hd,hf⟩ := Meter.all_costs L h hn p
  refine ⟨D,hd,?_⟩
  intro f
  obtain ⟨o,ho,hv,hc,hg,hb,_,_,ht,ha⟩ := hf f
  exact ⟨o,ho,hv,hc,hg,hb,ht.1,ht.2,ha⟩
omit he conn in
theorem correctedCosts (hn : 0 < n) (p : ℕ) :
    let j := (n^2).log2+1+(p+1)
    ∃ D : Finset (DP.Packed n j (p+1)), 2^p*D.card ≤ Fintype.card (DP.Packed n j (p+1)) ∧
      ∀ f : DP.Packed n j (p+1), ∃ o, Raised.wide_packed L j (p+1) f = some o ∧
        (∀ e ∈ o.result.edges, e ∈ (graph L).edgeSet) ∧
        o.result.edges.card^5 ≤ (3846400*j)^5*n^7 ∧
        (f ∉ D → PaperCheck.covers (graph L) (fun e => (weight L e : ℝ)) univ o.result.edges 4) ∧
        o.bits ≤ Meter.wordBits n p*(p+1) ∧
        (Raised.wide_packedBill L j (p+1) f).tests ≤ o.result.slots ∧
        (Raised.wide_packedBill L j (p+1) f).terms ≤ 2*(n-1)*(Raised.wide_packedBill L j (p+1) f).tests ∧
        Raised.total L p o (Raised.wide_packedBill L j (p+1) f) ≤ Raised.budget n L.length p := by
  obtain ⟨D,hd,hf⟩ := Raised.wide_all_costs L h hn p
  refine ⟨D,hd,?_⟩
  intro f
  obtain ⟨o,ho,hv,hc,hg,hb,_,_,ht,ha⟩ := hf f
  exact ⟨o,ho,hv,hc,hg,hb,ht.1,ht.2,ha⟩
end CostCheck
#print axioms CostCheck.correctedCosts
#print axioms CostCheck.tree
#print axioms CostCheck.light21
#print axioms CostCheck.light22
#print axioms CostCheck.allPairs

namespace PaperCheck
open SimpleGraph Finset LocalError.Network
variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
variable (G : SimpleGraph V) (w : Sym2 V → ℝ) (positive : ∀ e, 0 < w e)
include positive

theorem real21 (connected : ∀ s t : V, Nonempty (G.Walk s t)) (ε : ℝ) (he : 0 < ε) :
    ∃ K, covers G w univ K ε ∧ ∀ T, competitor G T →
      (∑ e ∈ K, w e) ≤ (1 + 540 * Fintype.card V / min 4 ε) * ∑ e ∈ T, w e := by
  obtain ⟨K,sp,h⟩ := theorem21Linear (N := ⟨G,w,positive⟩) connected he
  exact ⟨K,sp,fun T ht => h T ht.1 ht.2⟩

theorem increments (T : Finset (Sym2 V)) (ht : competitor G T)
    (hn : (∑ e ∈ T, w e) = (Fintype.card V : ℝ)/2)
    (ε : ℝ) (he : 0 < ε) (hu : ε ≤ 4) :
    ∃ K, T ⊆ K ∧ covers G w univ K ε ∧
      ε * (∑ e ∈ K \ T, w e) ≤ 270 * (Fintype.card V : ℝ)^2 ∧
      ε * (∑ e ∈ K, w e) ≤ 272 * (Fintype.card V : ℝ)^2 := by
  obtain ⟨K,inc,sp,extra,total⟩ := normalized21 (N := ⟨G,w,positive⟩) ht.2 ht.1 hn he hu
  refine ⟨K,inc,sp,?_,total⟩
  rw [sum_sdiff_eq_sub inc]
  exact extra
end PaperCheck
#print axioms PaperCheck.real21
#print axioms PaperCheck.increments

open Finset LocalError.Bernoulli LocalError.Clique in
theorem PaperCheck.largeDraw (C lower : ℕ) :
    ∃ r ≥ lower, 3 ≤ r ∧ ∃ B : Finset (Fin (r^2)), B.card = 6 ∧
      ∃ f : Fin (r^5) → Fin (r^2), (∀ x, f x ∈ B) ∧
        ∀ H, (unit (Fin (r^5))).Valid H →
          ∃ K, (unit (Fin (r^5))).Valid K ∧ H ⊆ K ∧
            (∀ x y, (unit (Fin (r^5))).Bridges H K x y r) ∧ C*r^7 < K.card := by
  let r := 2*C+3+lower
  obtain ⟨B,hb,_,pos,bad⟩ := uncapped C r (by unfold r; omega)
  obtain ⟨f,hf⟩ := card_pos.mp pos
  have hit (x : Fin (r^5)) := (mem_filter.mp hf).2 (mem_univ x)
  refine ⟨r,by unfold r;omega,by unfold r;omega,B,hb,f,fun x => (mem_filter.mp (hit x)).2,?_⟩
  intro H hv
  obtain ⟨⟨K,hk⟩,many⟩ := bad f hf H hv
  exact ⟨K,hk.1,hk.2.1,fun x y => hk.2.2 x (hit x) y (hit y),many K hk⟩
#print axioms PaperCheck.largeDraw

namespace CorrectedCheck
open Finset LocalError LocalError.Raised
variable {V : Type} [Fintype V] [DecidableEq V]

theorem both {t k : ℕ} (ht : 0 < t) (hn : 0 < Fintype.card V) (A B : Finset V)
    (ha : t ≤ 2*(A.card*k)) (hb : t ≤ 2*(B.card*k)) :
    let R := fun f : V → Fin t => univ.filter (fun v => (f v).val < min k t)
    let S := univ.filter (fun f => (R f).card ≤ 4*Fintype.card V*min k t/t)
    S.Nonempty ∧ 3*t^Fintype.card V ≤ 4*S.card ∧
      S.card ≤ 25*((S.filter (fun f => ¬Disjoint A (R f))).filter
        (fun f => ¬Disjoint B (R f))).card := by
  have h := accepts_three k ht hn
  rw [Fintype.card_fun,Fintype.card_fin] at h
  have he (f : V → Fin t) : Bernoulli.roots (Bernoulli.cut t k) f =
      univ.filter (fun v => (f v).val < min k t) := by
    ext
    simp [Bernoulli.roots,Bernoulli.cut]
  have hh := joint_hit A B ht hn ha hb
  have hl := space_live k ht hn
  simp only [space,cap,Bernoulli.accepts,Bernoulli.hits,he] at h hh hl
  exact ⟨hl,h,hh⟩

theorem real (G : SimpleGraph V) (w : Sym2 V → ℝ) (pos : ∀ e, 0 < w e) :
    ∃ K, PaperCheck.covers G w univ K 4 ∧
      K.card^5 ≤ (3846400*((Fintype.card V ^ 2).log2+1))^5 * (Fintype.card V)^7 :=
  corrected15 ⟨G,w,pos⟩
end CorrectedCheck
#print axioms CorrectedCheck.real
#print axioms CorrectedCheck.both
