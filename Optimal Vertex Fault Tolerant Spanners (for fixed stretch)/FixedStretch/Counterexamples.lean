import FixedStretch.Conventions

/-! Two failures of intermediate proof statements, neither a refutation
of the corresponding theorem. -/
namespace FixedStretch.Examples
open SimpleGraph VFTSpanners
open scoped ENNReal

theorem repeated : (∃ p : (⊤ : SimpleGraph Bool).Walk false false,
    p.length = 4 ∧ p.edges = List.replicate 4 s(false,true)) ∧
    ¬ (∃ p : (⊥ : SimpleGraph Bool).Walk false true, p.length = 3) := by
  have h : (⊤ : SimpleGraph Bool).Adj false true := by simp
  refine ⟨⟨.cons h (.cons h.symm (.cons h h.symm.toWalk)),rfl,?_⟩,?_⟩
  · simp [Adj.toWalk,List.replicate_succ,show s(true,false) = s(false,true) from Sym2.eq_swap]
  · rintro ⟨p,_⟩
    cases p with
    | cons h _ => exact h

abbrev V := Bool × Fin 7

def mark (x y : Fin 7) : Bool := decide (x+y = 0 ∨ x+y = 1 ∨ x+y = 3)

def base : SimpleGraph Bool := ⊤

def half (c : Bool) : SimpleGraph V where
  Adj a b := a.1 ≠ b.1 ∧ mark a.2 b.2 = c
  symm := ⟨by
    intro a b h
    exact ⟨h.1.symm,by simpa only [mark,add_comm b.2 a.2] using h.2⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

set_option maxHeartbeats 1000000 in
theorem common : ∀ (c : Bool) (i j : Fin 7), ∃ a, mark i a = c ∧ mark j a = c := by
  decide

theorem diameter (c : Bool) (x y : V) : ∃ p : (half c).Walk x y, p.length ≤ 3 := by
  by_cases hs : x.1 = y.1
  · obtain ⟨a,hx,hy⟩ := common c x.2 y.2
    have h1 : (half c).Adj x (!x.1,a) := ⟨by simp,hx⟩
    have h2 : (half c).Adj y (!x.1,a) := ⟨by simp [hs],hy⟩
    exact ⟨.cons h1 h2.symm.toWalk,by simp [Adj.toWalk]⟩
  · obtain ⟨a,ha,_⟩ := common c y.2 y.2
    obtain ⟨b,hb,hb'⟩ := common c x.2 a
    have h1 : (half c).Adj x (y.1,b) := ⟨hs,hb⟩
    have h2 : (half c).Adj (x.1,a) (y.1,b) := ⟨hs,hb'⟩
    have h3 : (half c).Adj y (x.1,a) := ⟨Ne.symm hs,ha⟩
    exact ⟨.cons h1 (.cons h2.symm h3.symm.toWalk),by simp [Adj.toWalk]⟩

theorem no_common (D : Fault V) (h₀ : Legal (half false) .edge 13 D)
    (h₁ : Legal (half true) .edge 13 D) : D.nodes = ∅ ∧ D.links = ∅ := by
  refine ⟨h₀.1,Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro e
  induction e with | _ a b =>
    intro he
    have ha := ((mem_edgeSet _).mp (h₀.2.2 _ he)).2
    have hb := ((mem_edgeSet _).mp (h₁.2.2 _ he)).2
    exact Bool.false_ne_true (ha.symm.trans hb)

private theorem unit_len {a b : V} (c : Bool) (p : (half c).Walk a b) :
    walkWeight unitW p = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih,unitW,add_comm]

noncomputable def answer (a b : V) : ℝ≥0∞ := if a = b then 0 else 3

theorem compatible (c : Bool) (a b : V) (D : Fault V)
    (h₀ : Legal (half false) .edge 13 D) (h₁ : Legal (half true) .edge 13 D) :
    dist (half c) unitW D a b ≤ answer a b ∧ answer a b ≤ 3 * dist (half c) unitW D a b := by
  obtain ⟨hn,he⟩ := no_common D h₀ h₁
  simp only [dist,hn,he,Finset.coe_empty,deleteEdges_empty]
  have hw : ∀ e : Sym2 V, 0 ≤ unitW e := fun _ => zero_le_one
  by_cases hab : a = b
  · subst b
    simp only [answer,ite_true]
    refine ⟨?_,zero_le⟩
    rw [← ENNReal.ofReal_zero]
    exact (distance_le_iff_exists_walk _ _ hw _ _ _ _ le_rfl).mpr
      ⟨.nil,by simp [Avoids],by simp⟩
  · simp only [answer,ite_eq_right hab]
    constructor
    · obtain ⟨p,hp⟩ := diameter c a b
      have hh := (distance_le_iff_exists_walk (half c) _ hw ∅ a b 3 (by norm_num)).mpr
        ⟨p,by simp [Avoids],by rw [unit_len]; exact_mod_cast hp⟩
      simpa using hh
    · have h : 1 ≤ faultDistance (half c) unitW ∅ a b := by
        apply le_iInf
        intro p
        have hl : 1 ≤ p.val.length := Nat.one_le_iff_ne_zero.mpr
          (fun h => hab (Walk.eq_of_length_eq_zero h))
        rw [unit_len,ENNReal.ofReal_natCast]
        exact_mod_cast hl
      simpa using mul_le_mul_of_nonneg_left h (show (0 : ℝ≥0∞) ≤ 3 by positivity)

theorem bad_pair :
    Critical (blow base 7) .edge 13 3 ∧
    half true ≤ blow base 7 ∧ half false ≤ blow base 7 ∧ half true ≠ half false ∧
    (∀ a b D, Legal (half true) .edge 13 D → Legal (half false) .edge 13 D →
      ∀ c, dist (half c) unitW D a b ≤ answer a b ∧
        answer a b ≤ 3 * dist (half c) unitW D a b) := by
  have hg : HighGirth base (2*2) := by
    intro a p hp
    have h := hp.nodup_dropLast_support
    have hle := List.Nodup.length_le_card h
    simp [Walk.length_support] at hle
    have := hp.three_le_length
    omega
  refine ⟨edge_three_critical hg (by decide),fun _ _ h => h.1,fun _ _ h => h.1,?_,
    fun a b D ht hf c => compatible c a b D hf ht⟩
  intro he
  have h : (half true).Adj (false,0) (true,0) := ⟨by decide,rfl⟩
  rw [he] at h
  exact Bool.false_ne_true h.2.symm

/-- A single decoder, with no graph identifier, works on both full domains. -/
theorem shared_decoder :
    ∃ read : V → V → Fault V → ℝ≥0∞,
      ∀ c a b D, Legal (half c) .edge 13 D →
        dist (half c) unitW D a b ≤ read a b D ∧
        read a b D ≤ 3 * dist (half c) unitW D a b := by
  classical
  refine ⟨fun a b D => if Legal (half false) .edge 13 D then
    if Legal (half true) .edge 13 D then answer a b else dist (half false) unitW D a b
    else dist (half true) unitW D a b,?_⟩
  have hh : ∀ z : ℝ≥0∞, z ≤ 3*z :=
    fun z => by
      simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ≥0∞) ≤ 3 by norm_num) (show 0 ≤ z from zero_le)
  intro c a b D hd
  dsimp only
  cases c
  · rw [ite_eq_left hd]
    split
    · exact compatible _ a b D hd (by assumption)
    · exact ⟨le_rfl,hh _⟩
  · rw [ite_eq_left hd]
    split
    · exact compatible _ a b D (by assumption) hd
    · exact ⟨le_rfl,hh _⟩

end FixedStretch.Examples
