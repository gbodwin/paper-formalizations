import PolynomialVFT.Correspondence

noncomputable section
namespace PolynomialVFT.Freeze
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] [Fintype V] {w : Sym2 V → ℝ} {E : Labels V}
  {x y : V} {k : ℕ} {d W : ℝ}

def test (w : Sym2 V → ℝ) (t : ℕ) : Test V := fun E e => miss w t E e univ

def Exact (w : Sym2 V → ℝ) (E : Labels V) (x y : V) (d : ℝ) :=
  (∃ p : (edgeGraph E).Walk x y, walkWeight w p = d) ∧
  ∀ p : (edgeGraph E).Walk x y, d ≤ walkWeight w p

omit [Fintype V] in
theorem Exact.distance (h : Exact w E x y d) :
    faultDistance (edgeGraph E) w ∅ x y = ENNReal.ofReal d := by
  obtain ⟨p,hp⟩ := h.1
  apply le_antisymm
  · exact (iInf_le (fun q : {q : (edgeGraph E).Walk x y // Avoids ∅ q} =>
      ENNReal.ofReal (walkWeight w q.val)) ⟨p,by simp [Avoids]⟩).trans (by rw [hp])
  exact le_iInf fun q => ENNReal.ofReal_le_ofReal (h.2 q.val)

omit [Fintype V] in
theorem oldWalk {e : Sym2 V} (p : (edgeGraph (insert e E)).Walk x y) (he : e ∉ p.edges) :
    ∃ q : (edgeGraph E).Walk x y, walkWeight w q = walkWeight w p := by
  have h : ∀ a ∈ p.edges, a ∈ (edgeGraph E).edgeSet := by
    intro a ha
    obtain ⟨hm,hn⟩ := (mem_edgeGraph _ _).mp (p.edges_subset_edgeSet ha)
    exact (mem_edgeGraph _ _).mpr ⟨(mem_insert.mp hm).resolve_left
      (fun h => he (h ▸ ha)),hn⟩
  exact ⟨p.transfer _ h,walkWeight_transfer _ _ _⟩

/-- A new accepted edge cannot improve an old distance at most k times its weight. -/
theorem freeze (hw : ∀ a, 0 ≤ w a) (hk : 1 ≤ k) (h : Exact w E x y d)
    {e : Sym2 V} (hd : d ≤ k*w e) (ha : test w (2*k-1) E e) :
    Exact w (insert e E) x y d := by
  obtain ⟨p,hp⟩ := h.1
  have sub : edgeGraph E ≤ edgeGraph (insert e E) := by
    apply edgeSet_subset_edgeSet.mp
    intro a hm
    obtain ⟨hh,hn⟩ := (mem_edgeGraph _ _).mp hm
    exact (mem_edgeGraph _ _).mpr ⟨mem_insert_of_mem hh,hn⟩
  refine ⟨⟨p.mapLe sub, by rw [walkWeight_mapLe,hp]⟩,?_⟩
  suffices H : ∀ q : (edgeGraph (insert e E)).Walk x y, q.IsPath → d ≤ walkWeight w q from
    fun q => (H q.bypass q.bypass_isPath).trans (walkWeight_bypass_le w hw q)
  intro q hq
  by_cases he : e ∈ q.edges
  · obtain ⟨u,v,hv,l,r,rfl,rfl⟩ := split_at_edge q he
    have hn := hq.isTrail.edges_nodup
    simp only [Walk.edges_append,Walk.edges_cons,List.nodup_append,List.nodup_cons] at hn
    obtain ⟨a,ha'⟩ := oldWalk (w:=w) l (fun h => hn.2.2 _ h _ (by simp) rfl)
    obtain ⟨b,hb⟩ := oldWalk (w:=w) r hn.2.1.1
    by_contra! hlt
    apply ha
    refine ⟨u,v,rfl,(a.reverse.append p).append b.reverse,fun _ _ => mem_univ _,?_⟩
    have cast : ((2*k-1 : ℕ) : ℝ) = 2*k-1 := by rw [Nat.cast_sub (by omega)];norm_num
    simp only [walkWeight_append,walkWeight_cons,cast] at hlt ⊢
    have rev {i j : V} (c : (edgeGraph E).Walk i j) :
        walkWeight w c.reverse = walkWeight w c := by simp [walkWeight]
    rw [rev,rev,ha',hp,hb]
    linarith
  obtain ⟨a,heq⟩ := oldWalk (w:=w) q he
  exact (h.2 a).trans_eq heq

/-- The prefix is processed from the tail. Every future test uses an edge of
weight at least W, also when multiple weights are tied. -/
theorem permanent (hw : ∀ a, 0 ≤ w a) (hk : 1 ≤ k)
    (l r : List (Sym2 V)) (hr : ∀ e ∈ r, W ≤ w e)
    (h : Exact w (run (test w (2*k-1)) l) x y d) (hd : d ≤ k*W) :
    Exact w (run (test w (2*k-1)) (r ++ l)) x y d := by
  induction r with
  | nil => exact h
  | cons e r ih =>
    have h' := ih (fun a ha => hr a (by simp [ha]))
    rw [List.cons_append,run]
    split
    · exact freeze hw hk h' (hd.trans (mul_le_mul_of_nonneg_left
        (hr e List.mem_cons_self) (by positivity))) (by assumption)
    exact h'

end PolynomialVFT.Freeze
