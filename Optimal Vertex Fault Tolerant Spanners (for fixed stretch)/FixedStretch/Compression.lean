import FixedStretch.Sketch
import FixedStretch.Rates

namespace FixedStretch.Grouping
set_option synthInstance.maxSize 1024
open SimpleGraph VFTSpanners Finset
open scoped ENNReal
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {t q f : ℕ}

/- Replacing every original surviving edge suffices for an all-pairs
comparison, even when neither graph includes the other. -/
omit [Fintype V] in
theorem comparison {H K : SimpleGraph V}
    (h : ∀ {x y}, H.Adj x y → ∃ p : K.Walk x y, p.length ≤ 3) (a b : V) :
    faultDistance K unitW ∅ a b ≤ 3 * faultDistance H unitW ∅ a b := by
  have hw : ∀ {x y} (p : H.Walk x y), ∃ z : K.Walk x y, z.length ≤ 3*p.length := by
    intro x y p
    induction p with
    | nil => exact ⟨.nil,by simp⟩
    | cons e _ ih =>
      obtain ⟨q,hq⟩ := h e
      obtain ⟨r,hr⟩ := ih
      exact ⟨q.append r,by rw [Walk.length_append,Walk.length_cons]; omega⟩
  unfold faultDistance
  rw [ENNReal.mul_iInf_of_ne (by norm_num) (by simp)]
  apply le_iInf
  intro p
  obtain ⟨z,hz⟩ := hw p.val
  apply le_trans (iInf_le (fun w : {w : K.Walk a b // Avoids ∅ w} =>
    ENNReal.ofReal (walkWeight unitW w.val)) ⟨z,by simp [Avoids]⟩)
  simp only [Consumer.unit_length,ENNReal.ofReal_natCast]
  exact_mod_cast hz

/-- The common decoder takes the largest distance among all compatible
inputs on which the fault query is legal. -/
def Compress (G : SimpleGraph V) (s f B : ℕ) : Prop :=
  ∃ (write : SimpleGraph V → List Bool) (read : Decoder V),
    (∀ H, (write H).length = B) ∧
    ∀ H ≤ G, ∀ a b D, Legal H .edge f D →
      dist H unitW D a b ≤ read (write H) a b D ∧
      read (write H) a b D ≤ (s : ℝ≥0∞)*dist H unitW D a b

omit [Fintype V] in
theorem decoder_iff {G : SimpleGraph V} (s f : ℕ)
    (write : SimpleGraph V → List Bool) :
    (∃ read : Decoder V, ∀ H ≤ G, ∀ a b D, Legal H .edge f D →
      dist H unitW D a b ≤ read (write H) a b D ∧
      read (write H) a b D ≤ (s : ℝ≥0∞)*dist H unitW D a b) ↔
    ∀ H ≤ G, ∀ K ≤ G, write H = write K →
      ∀ a b D, Legal H .edge f D → Legal K .edge f D →
      dist K unitW D a b ≤ (s : ℝ≥0∞) * dist H unitW D a b := by
  constructor
  · rintro ⟨read,h⟩ H hH K hK he a b D hD hD'
    have hc := (h H hH a b D hD).2
    rw [he] at hc
    exact (h K hK a b D hD').1.trans hc
  · intro h
    let read : Decoder V := fun w a b D =>
      ⨆ K : {K : SimpleGraph V // K ≤ G ∧ w = write K ∧ Legal K .edge f D},
        dist K.val unitW D a b
    refine ⟨read,?_⟩
    intro H hH a b D hD
    exact ⟨le_iSup (fun K : {K : SimpleGraph V // K ≤ G ∧ write H = write K ∧
      Legal K .edge f D} => dist K.val unitW D a b) ⟨H,hH,rfl,hD⟩,
      iSup_le fun K => h H hH K.val K.property.1 K.property.2.1 a b D hD K.property.2.2⟩

/-- Parameters n and m count base vertices and base edges.
L and B are bit widths for a copy index and a full vertex index with sentinels. -/
def cost (n m t q f L B : ℕ) : ℕ :=
  n*t*L + n*t*t*(2*f)*B + 2*m*t*(q*L + q*L)

theorem count_sketch (G : SimpleGraph V) (t q f L B : ℕ) (hq : q ≤ t)
    (hl : t+1 ≤ 2^L) (hb : Fintype.card V*t+1 ≤ 2^B) :
    Fintype.card (Sketch G t q f) ≤
      2^(cost (Fintype.card V) G.edgeFinset.card t q f L B) := by
  have hq' : q+1 ≤ 2^L := (Nat.succ_le_succ hq).trans hl
  simp only [Sketch,Labels,Point,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_option,dart_card_eq_twice_card_edges]
  unfold cost
  rw [pow_add _ (_ + _),pow_add]
  have he (a b : ℕ) : (2^a)^b = (2:ℕ)^(b*a) := by rw [← pow_mul,mul_comm]
  rw [Nat.mul_assoc (2^_) (2^_) (2^_)]
  refine Nat.mul_le_mul ?_ ?_
  · exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left hq' t) _).trans_eq
      (by rw [he,he]; ring)
  · refine Nat.mul_le_mul ?_ ?_
    · exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left
        (Nat.pow_le_pow_left hb (2*f)) t) t) _).trans_eq (by simp only [he,mul_assoc])
    · have h₁ := Nat.pow_le_pow_left hl q
      exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul h₁ h₁) t)
        _).trans_eq (by rw [he,← pow_add,he,he]; ring)

omit [Fintype V] in
theorem disprove {G : SimpleGraph V} [Fintype V] {s f B : ℕ}
    (h : Compress G s f B) (hb : B < G.edgeFinset.card) :
    ¬ InputBound G .edge s f := by
  rintro bound
  obtain ⟨write,read,hw,hr⟩ := h
  obtain ⟨H,_,hH⟩ := bound write read hr
  rw [hw] at hH
  omega

theorem compress (G : SimpleGraph V) (t q f s L B : ℕ)
    (hs : 3 ≤ s) (ht : t ≤ q*q) (hq : q ≤ t)
    (hl : t+1 ≤ 2^L) (hb : Fintype.card V*t+1 ≤ 2^B) :
    Compress (blow G t) s f (cost (Fintype.card V) G.edgeFinset.card t q f L B) := by
  classical
  let size := cost (Fintype.card V) G.edgeFinset.card t q f L B
  have hcard : Fintype.card (Sketch G t q f) ≤ Fintype.card (Fin size → Bool) := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact count_sketch G t q f L B hq hl hb
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  choose lab good using fun H : SimpleGraph (Point V t) => labels H f ht
  let write := fun H => List.ofFn (emb (sketch G f H (lab H)))
  have ok : ∃ read : Decoder (Point V t), ∀ H ≤ blow G t, ∀ a b D, Legal H .edge f D →
      dist H unitW D a b ≤ read (write H) a b D ∧
      read (write H) a b D ≤ (s : ℝ≥0∞)*dist H unitW D a b := by
    apply (decoder_iff s f write).mpr
    intro H hH K _ he a b D hd hd'
    have hh := emb.injective (List.ofFn_injective he)
    have hc := comparison (fun h => replace_edge hH (good H) (good K) hh D hd h) a b
    unfold dist
    rw [hd.1]
    exact hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) zero_le)
  obtain ⟨read,hread⟩ := ok
  exact ⟨write,read,fun H => by simp [write,size],hread⟩

end FixedStretch.Grouping
