import OnlineReachabilityPreservers.WillowRound

/-! Keep the cut fixed against all local exclusions in each round. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Willow
open Finset Comparison HalfCrossing Crest
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z : Fin n}
variable {h r m M : ℕ} {K : Type}

/-- Both tests use the same surviving positions, even for intermediate comparisons. -/
noncomputable def both (src : Family n p) (W h : ℕ) (key : Fin m → Cell n p → K)
    (S : Finset (Cell n p)) :=
  step src W h key S ∩ Crest.next src W 6 h key S

def cost (r h m : ℕ) := max (fee (2*r) h m) (Crest.fee (budget (2*r) h m))

theorem joint [Fintype K] {S : Finset (Cell n p)} (s : Sound src) (ph : 0 < h)
    (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M)
    (fail : ¬ RowBand.Flat n p 6 M (cost r h m)) (key : Fin m → Cell n p → K)
    (sub : S ⊆ pieceIncidences src univ) :
    r*(S \ both src (M/p) h key S).card < M := by
  have a := one (r := 2*r) s ph hp long cap (fun f => fail (f.weaken (le_max_left ..))) key sub
  have b := Crest.one_round (r := 2*r) s.1 s.2.1 (by decide) ph hp long cap
    (fun f => fail (f.weaken (le_max_right ..))) key S sub
  have incl : S \ both src (M/p) h key S ⊆
      (S \ step src (M/p) h key S) ∪ (S \ Crest.next src (M/p) 6 h key S) := by
    intro v hv
    obtain ⟨on,off⟩ := mem_sdiff.mp hv
    by_cases yes : v ∈ step src (M/p) h key S
    · exact mem_union_right _ (mem_sdiff.mpr ⟨on,fun h => off (mem_inter.mpr ⟨yes,h⟩)⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨on,yes⟩)
  have sum := Nat.mul_le_mul_left r ((card_le_card incl).trans (card_union_le ..))
  rw [mul_add] at sum
  rw [mul_assoc] at a b
  omega

noncomputable def layers (src : Family n p) (W h : ℕ) (keys : ℕ → Fin m → Cell n p → K)
    (S : Finset (Cell n p)) : ℕ → Finset (Cell n p)
  | 0 => S
  | d+1 => both src W h (keys d) (layers src W h keys S d)


theorem shrinking (src : Family n p) (W h : ℕ) (keys : ℕ → Fin m → Cell n p → K)
    (S : Finset (Cell n p)) : Antitone (layers src W h keys S) := by
  apply antitone_nat_of_succ_le
  intro d
  rw [layers]
  exact inter_subset_left.trans (filter_subset _ _)

theorem successor (src : Family n p) (W h : ℕ) (keys : ℕ → Fin m → Cell n p → K)
    (S : Finset (Cell n p)) (d : ℕ) (v : Cell n p) :
    v ∈ layers src W h keys S (d+1) ↔ v ∈ layers src W h keys S d ∧
      Stable src W h (keys d) (layers src W h keys S d) v ∧
      Ready src W 6 h (keys d) (layers src W h keys S d) v := by
  rw [layers]
  simp only [both,mem_inter,step,Crest.next,mem_filter]
  tauto

def Persistent (rows : Family n p) (r h m : ℕ) :=
  let M := mass rows
  ∀ src : Family n p, Rungs.Repair rows src →
    ∀ S ⊆ pieceIncidences src univ, ∀ (K : Type) [Fintype K],
      ∀ keys : ℕ → Fin m → Cell n p → K, ∀ d : ℕ, 0 < d →
        r*(S \ layers src (M/p) h keys S d).card < d*M

theorem repaired (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) 6)
    (w : Rungs.Repair rows src) : Sound src :=
  ⟨fun i => (w.sub i).nodup (ss i),
    localOrderAdmissible_of_sublist (half := true) ss w.sub ok,w.one,w.safe⟩

theorem persistence (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) 6)
    (ph : 0 < h) (hp : 0 < p) (long : p ≤ mass rows)
    (fail : ¬ RowBand.Flat n p 6 (mass rows) (cost r h m)) : Persistent rows r h m := by
  unfold Persistent
  intro M src w S part K _ keys d pd
  let A := layers src (M/p) h keys S
  have below (j) : A j ⊆ S := shrinking src (M/p) h keys S (Nat.zero_le j)
  have dropOne (j) : r*(A j \ A (j+1)).card < M :=
    joint (repaired ss ok w) ph hp long (sum_le_sum fun i _ => (w.sub i).length_le)
      fail (keys j) ((below j).trans part)
  have drop (j) : r*(S \ A (j+1)).card < r*(S \ A j).card + M := by
    have inc := shrinking src (M/p) h keys S (show j ≤ j+1 by omega)
    have sum : (S \ A (j+1)).card = (S \ A j).card + (A j \ A (j+1)).card := by
      rw [card_sdiff_of_subset (below (j+1)),card_sdiff_of_subset (below j),
        card_sdiff_of_subset (show A (j+1) ⊆ A j from inc)]
      have := card_le_card (below j)
      have := card_le_card (show A (j+1) ⊆ A j from inc)
      omega
    rw [sum,mul_add]
    exact Nat.add_lt_add_left (dropOne j) _
  have bound (j) : r*(S \ A j).card ≤ j*M := by
    induction j with
    | zero => simp [A,layers]
    | succ j ih => rw [Nat.succ_mul]; exact (drop j).le.trans (Nat.add_le_add_right ih _)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pd.ne'
  rw [Nat.succ_mul]
  exact (drop j).trans_le (Nat.add_le_add_right (bound j) _)


end OnlineReachabilityPreservers.Willow
