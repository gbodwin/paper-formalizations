import LightEFTSpanners.CorrectedPackingPotential

/-! Deterministic finite search with an explicit fuel bound. The
only graph test used here is one ordinary connectivity query. -/
namespace LightEFTSpanners.Pack
open Finset
variable {V E : Type*} {k : ℕ} [DecidableEq E]

abbrev Test (E : Type*) := Finset E → E → Bool
def Tests (G : Net V E) (can : Test E) := ∀ T e, can T e = true ↔ Spans G T e

def blocked (can : Test E) (p : Paint E k) (e : E) (i : Fin k) :=
  !(can (high p.level (p.tree i) (p.level e)) e)

def movable (can : Test E) (p : Paint E k) (e : E) (i : Fin k) (f : E) :=
  decide (f ∈ p.tree i ∧ p.level f < p.level e) && !(can ((p.tree i).erase f) e)

def improve (es : List E) (can : Test E) (p : Paint E k) (e : E) : Paint E k :=
  match (List.finRange k).find? (blocked can p e) with
  | none => raise p e
  | some i =>
    if can (p.tree i) e then
      match es.find? (movable can p e i) with
      | none => p
      | some f => load p i (insert e ((p.tree i).erase f))
    else load p i (insert e (p.tree i))

def available (D : Finset E) (p : Paint E k) (e : E) :=
  decide (e ∈ D ∧ ∀ i, e ∉ p.tree i)

def step (D : Finset E) (es : List E) (can : Test E) (p : Paint E k) : Paint E k :=
  match es.find? (available D p) with
  | none => p
  | some e => if p.level e < D.card+1 then improve es can p e else p

def steps (D : Finset E) (es : List E) (can : Test E) (k : ℕ) : ℕ → Paint E k :=
  Nat.rec (start E k) (fun _ p => step D es can p)

def paint (D : Finset E) (es : List E) (can : Test E) (k : ℕ) :=
  steps D es can k (limit D.card k + 1)

def Done (D : Finset E) (p : Paint E k) :=
  (∀ e ∈ D, ∃ i, e ∈ p.tree i) ∨ ∃ e ∈ D, D.card < p.level e

variable {G : Net V E} {D : Finset E} {es : List E}
  {can : Test E} {p : Paint E k} {e : E}

theorem improve_spec (hc : Tests G can) (hes : ∀ e ∈ D, e ∈ es)
    (h : Sound G D p) (he : e ∈ D) (hf : Free p e) (hb : p.level e < D.card+1) :
    Sound G D (improve es can p e) ∧ potential D p < potential D (improve es can p e) := by
  unfold improve
  cases hi : (List.finRange k).find? (blocked can p e) with
  | none =>
    have hall (i : Fin k) : Spans G (high p.level (p.tree i) (p.level e)) e := by
      have hh := List.find?_eq_none.mp hi i (by simp)
      simpa [blocked,hc _ _] using hh
    exact ⟨h.higher hb hall,potential_raise he p⟩
  | some i =>
    have hn : ¬ Spans G (high p.level (p.tree i) (p.level e)) e := by
      simpa [blocked,← hc _ _] using List.find?_some hi
    by_cases htest : can (p.tree i) e = true
    · simp only [htest,ite_true]
      cases hm : es.find? (movable can p e i) with
      | none =>
        obtain ⟨f,hf',hl,hp⟩ := pivot (h.forest i) ((hc _ _).mp htest) hn
        have hlt : p.level f < p.level e :=
          lt_of_not_ge fun hle => hl (mem_filter.mpr ⟨hf',hle⟩)
        have ht := List.find?_eq_none.mp hm f (hes f (h.sub i hf'))
        exact False.elim (ht (by simp [movable,hf',hlt,← hc _ _] at hp ⊢; exact hp))
      | some f =>
        have hh := List.find?_some hm
        have hr : (f ∈ p.tree i ∧ p.level f < p.level e) ∧
            ¬ Spans G ((p.tree i).erase f) e := by simpa [movable,← hc _ _] using hh
        exact ⟨h.swap he hf hr.1.2 hr.2,potential_swap D hf hr.1.1 hr.1.2⟩
    · simp only [htest]
      exact ⟨h.put he hf (mt (hc _ _).mpr htest),potential_put D hf i⟩

theorem step_spec (hc : Tests G can) (hes : ∀ e ∈ D, e ∈ es) (h : Sound G D p) :
    Sound G D (step D es can p) ∧
      (step D es can p = p ∧ Done D p ∨ potential D p < potential D (step D es can p)) := by
  unfold step
  cases hm : es.find? (available D p) with
  | none =>
    refine ⟨h,Or.inl ⟨rfl, Or.inl ?_⟩⟩
    intro e he
    by_contra! hn
    exact List.find?_eq_none.mp hm e (hes e he) (decide_eq_true ⟨he,hn⟩)
  | some e =>
    have ha := List.find?_some hm
    unfold available at ha
    obtain ⟨he,hf⟩ := of_decide_eq_true ha
    simp only
    split
    · rename_i hb
      obtain ⟨ha,hb'⟩ := improve_spec hc hes h he hf hb
      exact ⟨ha,Or.inr hb'⟩
    · rename_i hb
      exact ⟨h,Or.inl ⟨rfl,Or.inr ⟨e,he,by omega⟩⟩⟩

theorem steps_spec (hc : Tests G can) (hes : ∀ e ∈ D, e ∈ es) (k r : ℕ) :
    let z := steps D es can k r
    Sound G D z ∧ (step D es can z = z ∧ Done D z ∨ r ≤ potential D z) := by
  induction r with
  | zero => exact ⟨start_sound G D k,Or.inr (Nat.zero_le _)⟩
  | succ r ih =>
    let z := steps D es can k r
    have he : steps D es can k (r+1) = step D es can z := rfl
    dsimp only
    rw [he]
    obtain ⟨hg,hs⟩ := step_spec hc hes ih.1
    rcases hs with ⟨heq,hd⟩ | hlt
    · rw [heq]
      exact ⟨ih.1,Or.inl ⟨heq,hd⟩⟩
    · refine ⟨hg,Or.inr ?_⟩
      rcases ih.2 with ⟨heq,_⟩ | hle
      · exact (ne_of_lt hlt (congrArg (potential D) heq.symm)).elim
      · exact Nat.succ_le_of_lt (hle.trans_lt hlt)

theorem paint_spec (hc : Tests G can) (hes : ∀ e ∈ D, e ∈ es) (k : ℕ) :
    Sound G D (paint D es can k) ∧ Done D (paint D es can k) := by
  obtain ⟨hg,h⟩ := steps_spec hc hes k (limit D.card k + 1)
  exact ⟨hg,(h.resolve_right (Nat.not_succ_le_self _ ∘ (·.trans hg.le_limit))).2⟩

end LightEFTSpanners.Pack
