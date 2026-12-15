import OnlineReachabilityPreservers.WillowLabels

/-! From a failed round or a shortage of landing sites to both forms of output-average cleaning. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Willow
open Finset Comparison HalfCrossing Crest
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z : Fin n}

variable {r h m : ℕ}
def price (r h m : ℕ) := max 2 (cost r h m) * RowBand.loss 6 1

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (ph : 0 < h)
    (pos : 0 < mass rows) (test : ¬ Persistent rows r h m) :
    RowBand.Clean n p 6 (mass rows) (price r h m) := by
  by_cases long : p ≤ mass rows
  · have f : RowBand.Flat n p 6 (mass rows) (cost r h m) :=
      Classical.byContradiction fun bad => test (persistence ss free ph hp long bad)
    exact f.clean long pos (by decide) (by decide)
  have big : 0 < price r h m := Nat.mul_pos (by omega) (RowBand.loss_pos ..)
  have pay : mass rows ≤ price r h m * max n p :=
    (show mass rows ≤ max n p by omega).trans (Nat.le_mul_of_pos_left _ big)
  obtain ⟨v,hv,l,hl,out,nd,allowed,low,high,caps⟩ := Cascade.linear (k:=6) hn hp pos big pay
  exact ⟨v,hv,l,hl,out,nd,allowed.halfFree,low,high,caps⟩

theorem literal (valid : LiteralHalf 6 rows) (hn : 0 < n) (hp : 0 < p) (ph : 0 < h)
    (dense : n ≤ mass rows) (test : ¬ Persistent rows r h m) :
    ∃ v ≤ n, ∃ l ≤ p, ∃ out : Family v l, LiteralHalf 6 out ∧
      mass rows ≤ (18*price r h m)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=price r h m) rows valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by decide) hn hp dense
      (fun _ => indexed (fun i => (valid.2.1 i).2) valid.2.2 hn hp ph
        (hn.trans_le dense) test)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

/-- One can suppress different external rows at every proposed cut.
The lower test counts blocks and the upper test counts vertices. -/
def Poor (src : Family n p) (S : Finset (Cell n p)) (W h : ℕ) (v : Cell n p) :=
  ∀ t : ℕ, ∃ C : Finset (Fin p), C.card ≤ h ∧
    let F := view src (omitRows S v.1 C)
    (∃ A : Finset ℕ, A.card ≤ h ∧ ∀ x, Link F v.1 v.2 x true →
      block src W v.1 x < t → block src W v.1 x ∈ A) ∨
    (∃ B : Finset (Fin n), B.card ≤ h ∧ ∀ y, Start F v.1 v.2 y false →
      t ≤ block src W v.1 y → y ∈ B)

theorem Poor.unstable {S : Finset (Cell n p)} {v : Cell n p} (e : Poor src S W h v)
    (s : Sound src) : ¬ Stable src W h (keys src W) S v := by
  intro st
  obtain ⟨t,d⟩ := dispersed s st
  obtain ⟨C,hc,⟨A,ha,low⟩|⟨B,hb,high⟩⟩ := e t
  · obtain ⟨_,x,_,_,_,l,_,_,_,lt,_,_,off,_⟩ := d A ha ∅ (by simp) C hc
    exact off (low x l lt)
  obtain ⟨_,_,y,_,_,_,a,_,_,_,le,_,_,off⟩ := d ∅ (by simp) B hb C hc
  exact off (high y a le)

theorem shortage (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) 6)
    (w : Rungs.Repair rows src) {S : Finset (Cell n p)} (sub : S ⊆ pieceIncidences src univ)
    (enough : mass rows ≤ r*(S.filter (Poor src S (mass rows/p) h)).card) :
    ¬ Persistent rows r h 3 := by
  intro all
  let W := mass rows/p
  let k := fun _ : ℕ => keys src W
  have no := all src w S sub (Label n p) k 1 (by decide)
  rw [one_mul] at no
  refine no.not_ge (enough.trans (Nat.mul_le_mul_left _ (card_le_card ?_)))
  intro v hit
  obtain ⟨on,bad⟩ := mem_filter.mp hit
  exact mem_sdiff.mpr ⟨on,fun live => bad.unstable (repaired ss ok w)
    ((successor src W h k S 0 v).mp live).2.1⟩

end OnlineReachabilityPreservers.Willow
