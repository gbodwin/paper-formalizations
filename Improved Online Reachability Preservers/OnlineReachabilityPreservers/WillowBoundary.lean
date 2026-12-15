import OnlineReachabilityPreservers.WillowCleaning

/-! Exactly what remains for the output-average assertion of Lemma 23 at half cutoff six. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Willow
open Finset Comparison HalfCrossing Crest
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z : Fin n}

open RowBand
variable {b r h m t C : ℕ}

theorem obstruction (pb : 0 < b) (ph : 0 < h) (ht : 0 < t) (r m C : ℕ)
    (no : ¬ ∃ L, Literal 6 L) :
    ∃ n p, 0 < n ∧ 0 < p ∧ ∃ rows : Family n p, LiteralHalf 6 rows ∧
      HalfMaximum n p 6 (mass rows) ∧ Hard rows 6 b r ∧ Cove.Persistent rows 6 b r ∧
      Crest.Persistent rows 6 r h m ∧ Rungs.Obstructed rows t ∧
      Persistent rows r h m ∧ ¬ Flat n p 6 (mass rows) C := by
  obtain ⟨v,l,hv,hl,src,lit,top,hard,bands,game,height,bad⟩ :=
    Rungs.obstruction b h pb ph r m (max C (cost r h m)) ht no
  have long : l ≤ mass src := by have := hard.1.1; omega
  exact ⟨v,l,hv,hl,src,lit,top,hard,bands,game,height,
    persistence (fun i => (lit.2.1 i).2) lit.2.2 ph hl long
      (fun f => bad (f.weaken (le_max_right ..))),fun f => bad (f.weaken (le_max_left ..))⟩

def Remaining (b r h m t C : ℕ) : Prop :=
  ∀ ⦃n p : ℕ⦄, 0 < n → 0 < p → ∀ rows : Family n p, LiteralHalf 6 rows →
    HalfMaximum n p 6 (mass rows) → Hard rows 6 b r → Cove.Persistent rows 6 b r →
    Crest.Persistent rows 6 r h m → Rungs.Obstructed rows t → Persistent rows r h m →
    Flat n p 6 (mass rows) C

theorem literal_iff (pb : 0 < b) (ph : 0 < h) (ht : 0 < t) (r m : ℕ) :
    (∃ L, Literal 6 L) ↔ ∃ C, Remaining b r h m t C := by
  constructor
  · intro yes
    obtain ⟨C,all⟩ := (literal_iff_test (by decide : 6 ≤ 6) (by decide)).mp yes
    exact ⟨C,fun _ _ _ _ src lit _ hard _ _ _ _ =>
      all src (fun i => (lit.2.1 i).2) lit.2.2 (lt_of_le_of_lt (Nat.zero_le _) hard.1.1)⟩
  rintro ⟨C,all⟩
  by_contra no
  obtain ⟨n,p,hn,hp,src,lit,top,hard,bands,game,height,joint,noFlat⟩ :=
    obstruction pb ph ht r m C no
  exact noFlat (all hn hp src lit top hard bands game height joint)

theorem indexed_iff (pb : 0 < b) (ph : 0 < h) (ht : 0 < t) (r m : ℕ) :
    (∃ L, Indexed 6 L) ↔ ∃ C, Remaining b r h m t C :=
  (indexed_iff_test (by decide) (by decide)).trans
    ((literal_iff_test (by decide) (by decide)).symm.trans (literal_iff pb ph ht r m))

end OnlineReachabilityPreservers.Willow
