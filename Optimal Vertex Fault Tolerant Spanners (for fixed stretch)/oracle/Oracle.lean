import FixedStretch.Rates

/- Lines 185–186 and 200–201 of arXiv:1710.03164v1. -/
namespace FixedStretch.Oracle
open SimpleGraph VFTSpanners Finset
open scoped ENNReal
attribute [local instance] Classical.propDecidable

def width (n : ℕ) := 2 * max 1 (Nat.clog 2 n)

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; omega

theorem width_eq {n : ℕ} (hn : 2 ≤ n) : width n = 2 * Nat.clog 2 n := by
  rw [width,max_eq_right (Nat.clog_pos (by decide) hn)]

variable (V : Type) [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem words (m : ℕ) :
    Nonempty ((Fin m → Sym2 V) ↪ (Fin (m * width (Fintype.card V)) → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [mul_comm m, pow_mul]
  apply Nat.pow_le_pow_left
  have h := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := V))
  rw [Fintype.card_prod, ← sq] at h
  rw [width,mul_comm 2,pow_mul]
  exact h.trans (Nat.pow_le_pow_left ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))) _)

omit [DecidableEq V] in
/-- Enumerating all edges encodes a labelled graph, including its size in the
length of the Boolean list. No header or access to the input is required. -/
theorem graph_code :
    ∃ enc : SimpleGraph V → List Bool, Function.Injective enc ∧
      ∀ H, (enc H).length = H.edgeFinset.card * width (Fintype.card V) := by
  let code := fun m => Classical.choice (words V m)
  let slot := fun (S : Finset (Sym2 V)) (i : Fin S.card) => (S.equivFin.symm i).val
  let pack := fun (S : Finset (Sym2 V)) => List.ofFn (code S.card (slot S))
  have len (S) : (pack S).length = S.card * width (Fintype.card V) := List.length_ofFn
  have recover (S) (e : Sym2 V) : e ∈ S ↔ ∃ i, slot S i = e := by
    constructor
    · intro h
      exact ⟨S.equivFin ⟨e,h⟩,by simp [slot]⟩
    · rintro ⟨i,rfl⟩
      exact Subtype.property _
  have inj : Function.Injective pack := by
    intro S T he
    have hc := Nat.mul_right_cancel (width_pos (Fintype.card V))
      ((len S).symm.trans ((congrArg List.length he).trans (len T)))
    suffices ∀ (m n : ℕ) (a : Fin m → Sym2 V) (b : Fin n → Sym2 V), m = n →
        List.ofFn (code m a) = List.ofFn (code n b) →
        ∀ e, (∃ i, a i = e) ↔ (∃ i, b i = e) by
      ext e
      rw [recover,recover]
      exact this _ _ (slot S) (slot T) hc he e
    rintro m _ a b rfl hab
    rw [(code m).injective (List.ofFn_injective hab)]
    exact fun _ => Iff.rfl
  refine ⟨fun H => pack H.edgeFinset,?_,fun H => len H.edgeFinset⟩
  intro G H he
  have h : G.edgeFinset = H.edgeFinset := inj he
  ext a b
  rw [← mem_edgeSet,← mem_edgeSet,← mem_edgeFinset,← mem_edgeFinset,h]

variable {V}
omit [Fintype V] in
theorem lower {G H : SimpleGraph V} (h : H ≤ G) (a b : V) (D : Fault V) :
    dist G unitW D a b ≤ dist H unitW D a b := by
  have sub : H.deleteEdges D.links ≤ G.deleteEdges D.links := by
    apply edgeSet_subset_edgeSet.mp
    rw [edgeSet_deleteEdges,edgeSet_deleteEdges]
    exact fun _ he => ⟨edgeSet_mono h he.1,he.2⟩
  unfold dist faultDistance
  apply le_iInf
  intro p
  let q := p.val.mapLe sub
  have hq : Avoids D.nodes q := by simpa [q,Avoids] using p.property
  apply le_trans (iInf_le (fun w : {w : (G.deleteEdges D.links).Walk a b // Avoids D.nodes w} =>
    ENNReal.ofReal (walkWeight unitW w.val)) ⟨q,hq⟩)
  exact le_of_eq (congrArg ENNReal.ofReal (walkWeight_mapLe unitW p.val sub))

theorem reader (V : Type) [Fintype V] [DecidableEq V] :
    ∃ (enc : SimpleGraph V → List Bool) (read : Decoder V),
    (∀ H, (enc H).length = H.edgeFinset.card * width (Fintype.card V)) ∧
    ∀ m s f (G H : SimpleGraph V), Span m G H s f → ∀ a b D, Legal G m f D →
      dist G unitW D a b ≤ read (enc H) a b D ∧
      read (enc H) a b D ≤ (s : ℝ≥0∞)*dist G unitW D a b := by
  obtain ⟨enc,inj,len⟩ := graph_code V
  refine ⟨enc,fun w a b D => dist (Function.invFun enc w) unitW D a b,len,?_⟩
  intro m s f G H h a b D hd
  dsimp only
  rw [Function.leftInverse_invFun inj H]
  exact ⟨lower (by cases m <;> exact h.1) a b D,span_distance h D hd a b⟩

/-- One budget covers all input graphs of a given size. The ceiling in width
costs nothing on the two degenerate orders, where the edge count is zero. -/
theorem fits (m : Mode) (k f : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f) :
    ∃ bits : ℕ → ℕ, Fits m (2*k-1) f bits ∧
      ∀ n, (bits n)^k ≤ (72 * width n)^k * n^(k+1) * f^(k-1) := by
  let lim := fun n : ℕ => 72^k*n^(k+1)*f^(k-1)
  let bound := fun n => Nat.findGreatest (fun t : ℕ => t^k ≤ lim n) (lim n)
  refine ⟨fun n => bound n * width n,?_,?_⟩
  · intro X inst dec
    obtain ⟨write,read,len,ok⟩ := reader X
    have hs (G : SimpleGraph X) : ∃ H : SimpleGraph X, Span m G H (2*k-1) f ∧
        H.edgeFinset.card^k ≤ lim (Fintype.card X) := by
      obtain ⟨va,vc,ea,ec⟩ := theorem1 G unitW k f hk hf (fun _ => zero_le_one)
      cases m with
      | vertex => exact ⟨_,va,vc⟩
      | edge => exact ⟨_,ea,ec⟩
    choose H span card using hs
    refine ⟨fun G => write (H G),read,?_,fun G => ok m _ _ G _ (span G)⟩
    intro G
    rw [len]
    exact Nat.mul_le_mul_right _ (Nat.le_findGreatest
      ((Nat.le_self_pow (by omega : k ≠ 0) _).trans (card G)) (card G))
  · intro n
    have hb : bound n ^ k ≤ lim n := Nat.findGreatest_spec (P := fun t => t^k ≤ lim n) (Nat.zero_le (lim n))
      (by simp [Nat.zero_pow (by omega : 0 < k)])
    rw [mul_pow, mul_pow]
    apply le_trans (Nat.mul_le_mul_right _ hb)
    unfold lim
    exact le_of_eq (by ring)

/-- Six bits do not suffice to store arbitrary two-edge spanners on eight
labels losslessly, even if codes of every length from zero to six are used. -/
theorem six_bits :
    ¬ ∃ enc : SimpleGraph (Fin 8) → List Bool,
      (∀ H, H.edgeFinset.card = 2 → (enc H).length ≤ 2 * Nat.log 2 8) ∧
      ∀ G H, G.edgeFinset.card = 2 → H.edgeFinset.card = 2 → enc G = enc H → G = H := by
  rintro ⟨enc,len,inj⟩
  let T := (⊤ : SimpleGraph (Fin 8)).edgeFinset
  let S := T.powersetCard 2
  have exactSet (A : ↥S) : (edgeGraph A.val).edgeFinset = A.val := by
    ext e
    rw [mem_edgeFinset,mem_edgeGraph]
    exact ⟨And.left,fun he => ⟨he,(⊤ : SimpleGraph (Fin 8)).not_isDiag_of_mem_edgeFinset
      ((mem_powersetCard.mp A.property).1 he)⟩⟩
  have two (A : ↥S) : (edgeGraph A.val).edgeFinset.card = 2 :=
    (congrArg Finset.card (exactSet A)).trans (mem_powersetCard.mp A.property).2
  let c : ↥S → ↥(short 7) := fun A => ⟨enc (edgeGraph A.val),
    mem_short (lt_of_le_of_lt (len _ (two A)) (by decide))⟩
  have hi : Function.Injective c := by
    intro A B he
    have hg := inj _ _ (two A) (two B) (congrArg Subtype.val he)
    apply Subtype.ext
    rw [← exactSet A,← exactSet B,hg]
  have h := Fintype.card_le_of_injective c hi
  rw [Fintype.card_coe,Fintype.card_coe,show S.card = 378 by
    rw [show S = T.powersetCard 2 from rfl,card_powersetCard]
    unfold T
    rw [card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
    decide] at h
  have := short_count 7
  omega

end FixedStretch.Oracle
