import OnlineReachabilityPreservers.WillowAshTree

/-! Failure forces every small rooted tree at almost every incidence, for every admissible score. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ash
open Finset Comparison HalfCrossing Crest Willow
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z w : Fin n}
variable {r h : ℕ}

def Rich (src : Family n p) (W h : ℕ) (f : Score n p) (S : Finset (Cell n p))
    (v : Cell n p) (d : ℕ) :=
  ∀ P : ℕ → ℕ, (∀ j < d, P j ≤ j) →
    ∀ C : ℕ → Finset (Fin p), (∀ j < d, (C j).card ≤ h) → Tree src W f S v.1 v.2 d P C

def Persistent (rows : Family n p) (r h : ℕ) :=
  let M := mass rows
  ∀ src : Family n p, Rungs.Repair rows src →
    ∀ S ⊆ pieceIncidences src univ, ∀ f, Window src (view src S) (M/p) f →
      ∀ d : ℕ, 0 < d → d ≤ h →
        r*(S.filter fun v => ¬ Rich src (M/p) h f S v d).card < d*M

theorem persistence (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) 6)
    (ph : 0 < h) (hp : 0 < p) (long : p ≤ mass rows)
    (fail : ¬ RowBand.Flat n p 6 (mass rows) (cost r h)) : Persistent rows r h := by
  unfold Persistent
  intro M src w S part f q d pd budget
  have s := repaired ss ok w
  refine lt_of_le_of_lt (Nat.mul_le_mul_left r (card_le_card ?_))
    (surviving s ph hp long (sum_le_sum fun i _ => (w.sub i).length_le) fail q part pd)
  intro v hv
  obtain ⟨m,no⟩ := mem_filter.mp hv
  exact mem_sdiff.mpr ⟨m,fun on => no (fun P lt C few => grow s q on budget P lt C few)⟩

def price (r h : ℕ) := max 2 (cost r h) * RowBand.loss 6 1

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (ph : 0 < h)
    (pos : 0 < mass rows) (test : ¬ Persistent rows r h) :
    RowBand.Clean n p 6 (mass rows) (price r h) := by
  by_cases long : p ≤ mass rows
  · have f : RowBand.Flat n p 6 (mass rows) (cost r h) :=
      Classical.byContradiction fun bad => test (persistence ss free ph hp long bad)
    exact f.clean long pos (by decide) (by decide)
  have big : 0 < price r h := Nat.mul_pos (by omega) (RowBand.loss_pos ..)
  have pay : mass rows ≤ price r h * max n p :=
    (show mass rows ≤ max n p by omega).trans (Nat.le_mul_of_pos_left _ big)
  obtain ⟨v,hv,l,hl,out,nd,allowed,low,high,caps⟩ := Cascade.linear (k:=6) hn hp pos big pay
  exact ⟨v,hv,l,hl,out,nd,allowed.halfFree,low,high,caps⟩

theorem literal (valid : LiteralHalf 6 rows) (hn : 0 < n) (hp : 0 < p) (ph : 0 < h)
    (dense : n ≤ mass rows) (test : ¬ Persistent rows r h) :
    ∃ v ≤ n, ∃ l ≤ p, ∃ out : Family v l, LiteralHalf 6 out ∧
      mass rows ≤ (18*price r h)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=price r h) rows valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by decide) hn hp dense
      (fun _ => indexed (fun i => (valid.2.1 i).2) valid.2.2 hn hp ph
        (hn.trans_le dense) test)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

open RowBand

variable {b r h m t C : ℕ}

theorem obstruction (pb : 0 < b) (ph : 0 < h) (ht : 0 < t) (r m C : ℕ)
    (no : ¬ ∃ L, Literal 6 L) :
    ∃ n p, 0 < n ∧ 0 < p ∧ ∃ rows : Family n p, LiteralHalf 6 rows ∧
      HalfMaximum n p 6 (mass rows) ∧ Hard rows 6 b r ∧ Cove.Persistent rows 6 b r ∧
      Crest.Persistent rows 6 r h m ∧ Rungs.Obstructed rows t ∧
      Willow.Persistent rows r h m ∧ Persistent rows r h ∧ ¬ Flat n p 6 (mass rows) C := by
  obtain ⟨v,l,hv,hl,src,lit,top,hard,bands,game,height,joint,bad⟩ :=
    Willow.obstruction pb ph ht r m (max C (cost r h)) no
  have long : l ≤ mass src := by have := hard.1.1; omega
  exact ⟨v,l,hv,hl,src,lit,top,hard,bands,game,height,joint,
    persistence (fun i => (lit.2.1 i).2) lit.2.2 ph hl long
      (fun f => bad (f.weaken (le_max_right ..))),fun f => bad (f.weaken (le_max_left ..))⟩

def Remaining (b r h m t C : ℕ) : Prop :=
  ∀ ⦃n p : ℕ⦄, 0 < n → 0 < p → ∀ rows : Family n p, LiteralHalf 6 rows →
    HalfMaximum n p 6 (mass rows) → Hard rows 6 b r → Cove.Persistent rows 6 b r →
    Crest.Persistent rows 6 r h m → Rungs.Obstructed rows t → Willow.Persistent rows r h m → Persistent rows r h →
    Flat n p 6 (mass rows) C

theorem literal_iff (pb : 0 < b) (ph : 0 < h) (ht : 0 < t) (r m : ℕ) :
    (∃ L, Literal 6 L) ↔ ∃ C, Remaining b r h m t C := by
  constructor
  · intro yes
    obtain ⟨C,all⟩ := (literal_iff_test (by decide : 6 ≤ 6) (by decide)).mp yes
    exact ⟨C,fun _ _ _ _ src lit _ hard _ _ _ _ _ =>
      all src (fun i => (lit.2.1 i).2) lit.2.2 (lt_of_le_of_lt (Nat.zero_le _) hard.1.1)⟩
  rintro ⟨C,all⟩
  by_contra no
  obtain ⟨n,p,hn,hp,src,lit,top,hard,bands,game,height,joint,trees,noFlat⟩ :=
    obstruction pb ph ht r m C no
  exact noFlat (all hn hp src lit top hard bands game height joint trees)

theorem indexed_iff (pb : 0 < b) (ph : 0 < h) (ht : 0 < t) (r m : ℕ) :
    (∃ L, Indexed 6 L) ↔ ∃ C, Remaining b r h m t C :=
  (indexed_iff_test (by decide) (by decide)).trans
    ((literal_iff_test (by decide) (by decide)).symm.trans (literal_iff pb ph ht r m))


end OnlineReachabilityPreservers.Ash
