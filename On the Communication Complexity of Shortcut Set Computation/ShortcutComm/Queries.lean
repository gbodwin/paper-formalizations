import ShortcutComm.Cover

/-! The interactive contracts of Lemmas 15, 19 and 23, including arbitrary
finite prefixes and repeated unsuccessful queries. A batch containing no
new marks is visibly empty from the shared state and costs no bits. -/

namespace ShortcutComm.Queries
open Labels Cover Protocol
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {A B : Graph V}
  {M N : Finset V} {D L : ℕ} {t : Tables V}

def update (M N : Finset V) (D : ℕ) (t : Tables V) :
    Protocol (Graph V) (Graph V) (Tables V) :=
  if M = N then done t else refresh N D t

theorem update_spec (ht : Stable A B M D t) (hm : M ⊆ N) :
    Stable A B N D ((update M N D t).out A B) ∧
    (update M N D t).cost A B +
      (3 * weight ((update M N D t).out A B) + 2 * M.card) * wordBits V D ≤
      (3 * weight t + 2 * N.card) * wordBits V D := by
  unfold update
  split
  · subst N; simpa using ht
  · rename_i h
    obtain ⟨hz,_,hc⟩ := mark_spec ht hm
    have he := Finset.card_lt_card (show M ⊂ N from
      ⟨hm,fun h' => h (Finset.Subset.antisymm hm h')⟩)
    refine ⟨hz,?_⟩
    rw [Nat.add_mul,← Nat.add_assoc]
    apply le_trans (Nat.add_le_add_right hc _)
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

/-- Any finite trace of public monotone updates. The next set can be
chosen after observing the preceding public messages. -/
inductive Updates (A B : Graph V) (D : ℕ) : Finset V → Tables V → ℕ → Prop where
  | stop (M : Finset V) (t : Tables V) : Updates A B D M t 0
  | next {M N : Finset V} {t : Tables V} {b : ℕ} (h : M ⊆ N) (tail : Updates A B D N ((update M N D t).out A B) b) :
      Updates A B D M t ((update M N D t).cost A B + b)

theorem Updates.amortized {b : ℕ} (u : Updates A B D M t b) (ht : Stable A B M D t) :
    b + 2 * M.card * wordBits V D ≤ (3 * weight t + 2 * Fintype.card V) * wordBits V D := by
  induction u with
  | stop m t =>
    rw [Nat.zero_add]
    exact Nat.mul_le_mul_right _ (by have := m.card_le_univ; omega)
  | @next m n s b hm _ ih =>
    obtain ⟨hz,hc⟩ := update_spec ht hm
    have h := ih hz
    rw [Nat.add_mul,Nat.add_mul] at hc
    rw [Nat.add_mul] at h ⊢
    omega

/-- Lemma 19 with the termination messages included. -/
theorem Updates.bits {b : ℕ} (u : Updates A B D M t b) (ht : Stable A B M D t) :
    b ≤ (6 * (Fintype.card V * D) + 2 * Fintype.card V) * wordBits V D := by
  exact le_trans (Nat.le_add_right _ _) (le_trans (u.amortized ht)
    (Nat.mul_le_mul_right _ (by have := ht.weight_le; omega)))

open Classical in
def ask (D : ℕ) (t : Tables V) : Protocol (Graph V) (Graph V) (List V) :=
  if h : Demand D t then extract (combined t) h.choose else done []

def mark (M : Finset V) (p : List V) := M ∪ (fresh M p).toFinset

omit [Fintype V] in
theorem marks_all (M : Finset V) (p : List V) : mark M p = M ∪ p.toFinset := by
  ext v
  by_cases h : v ∈ M <;> simp [mark,fresh,h]

/-- Lemma 15. A successful query recovers the entire original route.
Its cost is counted separately from the subsequent marking update. -/
theorem ask_spec (hg : DAG (A ⊔ B)) (ht : Stable A B M D t) :
    let p := (ask D t).out A B
    (ask D t).cost A B = p.length * voteBits V ∧
    ((p = [] ∧ ∀ x xs, Route (A ⊔ B) x xs → 2 * (fresh M (x :: xs)).length < D) ∨
      (∃ x xs, p = x :: xs ∧ Route (A ⊔ B) x xs ∧
        D ≤ 2 * (fresh M p).length ∧ (mark M p).card = M.card + (fresh M p).length)) := by
  unfold ask
  split
  · rename_i h
    obtain ⟨xs,he,hp,hc⟩ := extract_spec hg ht.fixed h.choose
    have hs : D ≤ 2 * (fresh M (h.choose :: xs)).length := by
      have h1 := h.choose_spec.1
      have h2 := hp.count
      omega
    exact ⟨hc,Or.inr ⟨_,_,he,hp.route,he.symm ▸ hs,
      he.symm ▸ (segment_of_route hg hp.route hs).size⟩⟩
  · rename_i h
    exact ⟨by simp,Or.inl ⟨rfl,fun _ _ p => no_path ht.fixed (small_of_no_demand h) p⟩⟩

end
end ShortcutComm.Queries
