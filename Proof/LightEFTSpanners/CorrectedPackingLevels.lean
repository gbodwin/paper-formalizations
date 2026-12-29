import LightEFTSpanners.CorrectedPackingSpan

/-! Integer heights for packing disjoint forests. A free edge at level h
is raised if already spanned at level h in every color. Otherwise
it enters a forest, displacing at most one strictly lower edge. -/
namespace LightEFTSpanners.Pack
open Finset
variable {V E : Type*} {k : ℕ}

structure Paint (E : Type*) (k : ℕ) where
  tree : Fin k → Finset E
  level : E → ℕ

def high (l : E → ℕ) (T : Finset E) (t : ℕ) := T.filter fun f => t ≤ l f
def Free (p : Paint E k) (e : E) := ∀ i, e ∉ p.tree i

variable [DecidableEq E]
structure Sound (G : Net V E) (D : Finset E) (p : Paint E k) : Prop where
  sub : ∀ i, p.tree i ⊆ D
  disj : Pairwise fun i j => Disjoint (p.tree i) (p.tree j)
  forest : ∀ i, Forest G (p.tree i)
  bound : ∀ e ∈ D, p.level e ≤ D.card + 1
  spans : ∀ e ∈ D, ∀ t < p.level e, ∀ i, Spans G (high p.level (p.tree i) t) e

def start (E : Type*) (k : ℕ) : Paint E k := ⟨fun _ => ∅,fun _ => 0⟩
def raise (p : Paint E k) (e : E) : Paint E k :=
  ⟨p.tree,Function.update p.level e (p.level e + 1)⟩
def load (p : Paint E k) (i : Fin k) (U : Finset E) : Paint E k :=
  ⟨Function.update p.tree i U,p.level⟩

variable {G : Net V E} {D T U : Finset E} {p : Paint E k} {e f : E}
  {i : Fin k} {l : E → ℕ} {t : ℕ}

omit [DecidableEq E] in
theorem high_mono (l : E → ℕ) (h : T ⊆ U) (t : ℕ) : high l T t ⊆ high l U t :=
  filter_subset_filter _ h

theorem start_sound (G : Net V E) (D : Finset E) (k : ℕ) :
    Sound G D (start E k) :=
  ⟨fun _ => empty_subset _,fun _ _ _ => disjoint_empty_left _,
   fun _ => empty_forest _,fun _ _ => Nat.zero_le _,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Sound.higher (h : Sound G D p) (hb : p.level e < D.card + 1)
    (hc : ∀ i, Spans G (high p.level (p.tree i) (p.level e)) e) :
    Sound G D (raise p e) := by
  have hm (f : E) : p.level f ≤ (raise p e).level f := by
    by_cases hf : f = e <;> simp [raise,hf]
  refine ⟨h.sub,h.disj,h.forest,?_,?_⟩
  · intro f hf
    by_cases he : f = e
    · simpa [raise,he] using hb
    · simpa [raise,he] using h.bound f hf
  · intro f hf t ht i
    have hs : Spans G (high p.level (p.tree i) t) f := by
      by_cases he : f = e
      · subst f
        simp [raise] at ht
        rcases ht.eq_or_lt with heq|hlt
        · rw [heq]
          exact hc i
        · exact h.spans e hf t hlt i
      · exact h.spans f hf t (by simpa [raise,he] using ht) i
    apply hs.mono
    intro g hg
    obtain ⟨hg',hle⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨hg',hle.trans (hm _)⟩

theorem Sound.change (h : Sound G D p) (he : e ∈ D) (hf : Free p e)
    (hu : U ⊆ insert e (p.tree i)) (ha : Forest G U)
    (hs : ∀ t, ∀ f ∈ high p.level (p.tree i) t, Spans G (high p.level U t) f) :
    Sound G D (load p i U) := by
  have hdis (j : Fin k) (hn : i ≠ j) : Disjoint U (p.tree j) :=
    Disjoint.mono_left hu (disjoint_insert_left.mpr ⟨hf j,h.disj hn⟩)
  refine ⟨?_,?_,?_,h.bound,?_⟩
  · intro j
    by_cases hj : j = i
    · simpa [load,hj] using hu.trans (insert_subset he (h.sub i))
    · simpa [load,hj] using h.sub j
  · intro j r hn
    by_cases hj : j = i
    · subst j
      simpa [load,Ne.symm hn] using hdis r hn
    by_cases hr : r = i
    · subst r
      simpa [load,hj] using (hdis j hn.symm).symm
    simpa [load,hj,hr] using h.disj hn
  · intro j
    by_cases hj : j = i
    · simpa [load,hj] using ha
    · simpa [load,hj] using h.forest j
  · intro f hF t ht j
    by_cases hj : j = i
    · simpa [load,hj] using (h.spans f hF t ht i).trans (hs t)
    · simpa [load,hj] using h.spans f hF t ht j

theorem Sound.put (h : Sound G D p) (he : e ∈ D) (hf : Free p e)
    (hs : ¬ Spans G (p.tree i) e) :
    Sound G D (load p i (insert e (p.tree i))) :=
  h.change he hf Subset.rfl ((h.forest i).grow hs)
    (fun t _ hmem => mem_spans (high_mono _ (subset_insert _ _) t hmem))

theorem Sound.swap (h : Sound G D p) (he : e ∈ D) (hf : Free p e)
    (hlevel : p.level f < p.level e) (hs : ¬ Spans G ((p.tree i).erase f) e) :
    Sound G D (load p i (insert e ((p.tree i).erase f))) := by
  refine h.change he hf (insert_subset_insert e (erase_subset _ _))
    (((h.forest i).subset (erase_subset _ _)).grow hs) ?_
  intro t g hg
  obtain ⟨hgi,ht⟩ := mem_filter.mp hg
  by_cases hgf : g = f
  · subst g
    have hlt := ht.trans_lt hlevel
    have hsp := h.spans e he t hlt i
    let B := high p.level ((p.tree i).erase f) t
    have hn : ¬ Spans G B e := fun h => hs (h.mono (filter_subset _ _))
    have hsub : high p.level (p.tree i) t ⊆ insert f B := by
      intro x hx
      obtain ⟨hxi,hxt⟩ := mem_filter.mp hx
      by_cases heq : x = f
      · exact mem_insert.mpr (Or.inl heq)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨heq,hxi⟩,hxt⟩))
    exact (spans_exchange (hsp.mono hsub) hn).mono
      (insert_subset (mem_filter.mpr ⟨mem_insert_self ..,hlt.le⟩)
        (high_mono _ (subset_insert _ _) _))
  · exact mem_spans (mem_filter.mpr
      ⟨mem_insert_of_mem (mem_erase.mpr ⟨hgf,hgi⟩),ht⟩)

end LightEFTSpanners.Pack
