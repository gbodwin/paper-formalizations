import Mathlib.Data.Finset.Max
import ShortcutComm.Refresh
import ShortcutComm.Extract

/-! Appendix B.3. Every party sends at most one nonempty message
per vertex. At most 2n synchronous exchanges suffice. -/

namespace ShortcutComm.Capped
open Labels Protocol
noncomputable section

structure Cache (V : Type) where
  sent : Finset V
  value : Lab V

abbrev State (V : Type) := Cache V × Cache V

variable {V : Type} [DecidableEq V] {x : V} {K : ℕ}
  {s : State V} {a : Cache V} {l : Lab V} {A B G : Graph V}

def finalSet (s : State V) := s.1.sent ∩ s.2.sent

def labels (K : ℕ) (s : State V) : Lab V :=
  fun x => min K (1 + max (s.1.value x) (s.2.value x))

def record (a : Cache V) : Word V K → Cache V
  | none => a
  | some (x,i) => ⟨insert x a.sent, fun y => if y = x then i.val else a.value y⟩

def eligible (G : Graph V) (a : Cache V) (s : State V) (x : V) :=
  x ∉ a.sent ∧ ∀ y, G x y → y ∈ finalSet s

variable [Fintype V]

def Correct (G : Graph V) (l : Lab V) (a : Cache V) :=
  ∀ x ∈ a.sent, a.value x = best G l x

theorem correct_labels (hl : Fixed (A ⊔ B) ∅ K l)
    (ha : Correct A l s.1) (hb : Correct B l s.2) (hx : x ∈ finalSet s) :
    labels K s x = l x := by
  obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hx
  unfold labels
  rw [ha x h1,hb x h2,← best_union]
  simpa [point] using (hl.eq x).symm

open Classical in
def offer (K : ℕ) (s : State V) (a : Cache V) (G : Graph V) : Word V K :=
  if h : ∃ x, eligible G a s x then
    some (h.choose, ⟨best G (labels K s) h.choose, Nat.lt_succ_of_le
      (Finset.sup_le fun _ _ => Nat.min_le_left _ _)⟩)
  else none

theorem update (K : ℕ) (he : ∀ x ∈ finalSet s, labels K s x = l x) (ha : Correct G l a) :
    let b := record a (offer K s a G)
    Correct G l b ∧ a.sent.card ≤ b.sent.card ∧
      ((∃ x, eligible G a s x) → a.sent.card < b.sent.card) := by
  classical
  unfold offer
  split
  · rename_i h
    obtain ⟨hx,hf⟩ := h.choose_spec
    have eq : best G (labels K s) h.choose = best G l h.choose := by
      apply Finset.sup_congr rfl
      exact fun y hy => he y (hf y (mem_succs.mp hy))
    refine ⟨?_,?_,?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with heq | hm
      · subst y; simp [record,eq]
      · have hn : y ≠ h.choose := fun e => hx (e ▸ hm)
        simp [record,hn,ha y hm]
    · simp [record,Finset.card_insert_of_notMem hx]
    · simp [record,Finset.card_insert_of_notMem hx]
  · rename_i hn
    exact ⟨ha,le_rfl,fun h => (hn h).elim⟩

theorem sink (hg : DAG (A ⊔ B)) (hu : finalSet s ≠ Finset.univ) :
    (∃ x, eligible A s.1 s x) ∨ (∃ x, eligible B s.2 s x) := by
  let u := Finset.univ \ finalSet s
  have hne : u.Nonempty := by
    by_contra h
    apply hu
    exact Finset.eq_univ_of_forall fun x => by
      by_contra hn
      exact h ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,hn⟩⟩
  obtain ⟨x,hx,hm⟩ := Finset.exists_min_image u (fun y => (future (A ⊔ B) y).card) hne
  have hf : ∀ y, (A ⊔ B : Graph V) x y → y ∈ finalSet s := by
    intro y e
    by_contra hn
    exact (Nat.not_le_of_lt (future_lt hg e))
      (hm y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y,hn⟩))
  have hn := (Finset.mem_sdiff.mp hx).2
  by_cases h : x ∈ s.1.sent
  · exact .inr ⟨x,fun hb => hn (Finset.mem_inter.mpr ⟨h,hb⟩),fun y e => hf y (.inr e)⟩
  · exact .inl ⟨x,h,fun y e => hf y (.inl e)⟩

def progress (s : State V) := s.1.sent.card + s.2.sent.card

theorem incomplete (hu : finalSet s ≠ Finset.univ) :
    progress s < 2 * Fintype.card V := by
  have ha := Finset.card_le_univ s.1.sent
  have hb := Finset.card_le_univ s.2.sent
  unfold progress
  by_contra hh
  apply hu
  have h1 := Finset.eq_of_subset_of_card_le (Finset.subset_univ s.1.sent)
    (by rw [Finset.card_univ]; omega)
  have h2 := Finset.eq_of_subset_of_card_le (Finset.subset_univ s.2.sent)
    (by rw [Finset.card_univ]; omega)
  simp [finalSet,h1,h2]

def advance (K : ℕ) (s : State V) : Protocol (Graph V) (Graph V) (State V) :=
  (exchange (offer K s s.1) (offer K s s.2)).map fun m =>
    (record s.1 m.1, record s.2 m.2)

theorem advance_spec (hl : Fixed (A ⊔ B) ∅ K l)
    (ha : Correct A l s.1) (hb : Correct B l s.2)
    (hg : DAG (A ⊔ B)) (hu : finalSet s ≠ Finset.univ) :
    let t := (advance K s).out A B
    Correct A l t.1 ∧ Correct B l t.2 ∧ progress s < progress t ∧
      (advance K s).cost A B = 2 * wordBits V K := by
  have he := fun x hx => correct_labels (x := x) hl ha hb hx
  obtain ⟨ca,ma,sa⟩ := update K he ha
  obtain ⟨cb,mb,sb⟩ := update K he hb
  simp only [advance,out_map,cost_map,out_exchange,cost_exchange]
  refine ⟨ca,cb,?_,rfl⟩
  rcases sink hg hu with h | h
  · exact Nat.add_lt_add_of_lt_of_le (sa h) mb
  · exact Nat.add_lt_add_of_le_of_lt ma (sb h)

def loop (K : ℕ) : ℕ → State V → Protocol (Graph V) (Graph V) (Lab V)
  | 0, s => done (labels K s)
  | m+1, s => if finalSet s = Finset.univ then done (labels K s)
      else (advance K s).bind (loop K m)

theorem loop_spec (hl : Fixed (A ⊔ B) ∅ K l) (hg : DAG (A ⊔ B))
    (ha : Correct A l s.1) (hb : Correct B l s.2) (m : ℕ)
    (hm : 2 * Fintype.card V ≤ progress s + m) :
    (loop K m s).out A B = l ∧ (loop K m s).cost A B ≤ m * (2 * wordBits V K) := by
  induction m generalizing s with
  | zero =>
    have hu : finalSet s = Finset.univ := by
      by_contra hn
      have := incomplete hn
      omega
    exact ⟨funext fun x => correct_labels hl ha hb (hu.symm ▸ Finset.mem_univ x), by simp [loop]⟩
  | succ m ih =>
    rw [loop]
    split
    · rename_i hu
      exact ⟨funext fun x => correct_labels hl ha hb (hu.symm ▸ Finset.mem_univ x),by simp⟩
    · rename_i hn
      obtain ⟨ca,cb,hp,hc⟩ := advance_spec hl ha hb hg hn
      obtain ⟨ho,ht⟩ := ih ca cb (by omega)
      rw [out_bind,cost_bind,hc,Nat.succ_mul m]
      exact ⟨ho,by omega⟩

def capped (V : Type) [Fintype V] [DecidableEq V] (K : ℕ) :=
  loop K (2 * Fintype.card V) (V := V) (⟨∅,fun _ => 0⟩,⟨∅,fun _ => 0⟩)

/-- Lemma 29. `init_spec` supplies a comparison solution in the proof only. -/
theorem capped_spec (hk : 1 ≤ K) (hg : DAG (A ⊔ B)) :
    Fixed (A ⊔ B) ∅ K ((capped V K).out A B) ∧
    (capped V K).cost A B ≤ 2 * Fintype.card V * (2 * wordBits V K) := by
  have hl := (init_spec A B hk).1.fixed
  unfold capped
  obtain ⟨ho,hc⟩ := loop_spec (s := (⟨∅,fun _ => 0⟩,⟨∅,fun _ => 0⟩)) hl hg
    (by simp [Correct]) (by simp [Correct]) (2 * Fintype.card V) (by simp [progress])
  exact ⟨ho.symm ▸ hl,hc⟩

end
end ShortcutComm.Capped
