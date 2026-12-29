import InsertTokenBlock

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

theorem tokenSlotContents_append {k : ℕ} (a b : List (Option (TokenBlockRef k))) :
    tokenSlotContents (a++b) = tokenSlotContents a + tokenSlotContents b := by
  induction a with
  | nil => simp [tokenSlotContents]
  | cons head tail ih =>
    cases head <;> simp [tokenSlotContents,ih,add_assoc]

theorem TokenSlotsAt.append {k addr h base past : ℕ} {mem : ℕ → ℕ}
    {a b : List (Option (TokenBlockRef k))}
    (ha : TokenSlotsAt mem base past addr h a)
    (hb : TokenSlotsAt mem base past (addr+a.length) (h+a.length) b) :
    TokenSlotsAt mem base past addr h (a++b) := by
  induction a generalizing addr h with
  | nil => exact hb
  | cons head tail ih =>
    have hAddr : addr+1+tail.length = addr+(head::tail).length := by simp; omega
    have hH : h+1+tail.length = h+(head::tail).length := by simp; omega
    have hb' : TokenSlotsAt mem base past (addr+1+tail.length) (h+1+tail.length) b := by
      rw [hAddr,hH]
      exact hb
    cases head with
    | none =>
      obtain ⟨hRead,hRest⟩ := ha
      exact ⟨hRead,ih hRest hb'⟩
    | some block =>
      obtain ⟨hRead,hBlock,hRest⟩ := ha
      exact ⟨hRead,hBlock,ih hRest hb'⟩

theorem TokenSlotsAt.zeros {k addr h base past len : ℕ} {mem : ℕ → ℕ}
    (hZero : ∀ a, addr ≤ a → a < addr+len → mem a = 0) :
    TokenSlotsAt (k := k) mem base past addr h (List.replicate len none) := by
  induction len generalizing addr h with
  | zero => trivial
  | succ len ih =>
    exact ⟨hZero addr le_rfl (by omega),ih (fun a ha hb => hZero a (by omega) (by omega))⟩

private theorem tokenSlotContents_card_full {k addr h base past : ℕ} {mem : ℕ → ℕ}
    {slots : List (Option (TokenBlockRef k))} (hSlots : TokenSlotsAt mem base past addr h slots)
    (hFull : none ∉ slots) :
    (tokenSlotContents slots).card+2^h = 2^(h+slots.length) := by
  induction slots generalizing addr h with
  | nil => simp [tokenSlotContents]
  | cons head rest ih =>
    have hRest : none ∉ rest := fun hn => hFull (List.mem_cons_of_mem _ hn)
    cases head with
    | none => exact (hFull List.mem_cons_self).elim
    | some block =>
      obtain ⟨_,hBlock,hLayout⟩ := hSlots
      have hCounts := ih hLayout hRest
      rw [show h+1+rest.length = h+(some block::rest).length by simp; omega] at hCounts
      simp only [tokenSlotContents,Multiset.card_add,Multiset.coe_card,hBlock.length]
      rw [← hCounts,pow_succ]
      omega

/-- A complete incoming tree fits when the total after insertion is below
the next power of two. This supplies the free-slot premise of the carry. -/
theorem TokenSlotsAt.hasFree {k addr h base past : ℕ} {mem : ℕ → ℕ}
    {slots : List (Option (TokenBlockRef k))} (hSlots : TokenSlotsAt mem base past addr h slots)
    (hCapacity : (tokenSlotContents slots).card+2^h < 2^(h+slots.length)) :
    none ∈ slots := by
  by_contra hFull
  exact (Nat.ne_of_lt hCapacity) (tokenSlotContents_card_full hSlots hFull)

end GreedyShortcuts.ChainCoverFlow.SparseInput
