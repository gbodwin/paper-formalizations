import UniqueShortestPaths.Reversal

/-! Author-approved §4.3 repair. Conservation uses directed arcs at each
commodity. Only aggregate use is compared on unordered edges. Reversing
the backward commodity before averaging retains its prescribed boundary. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V I : Type*} [Fintype V] [Fintype I] {P : I → Path V}

def URival (F G : I → Vector V) :=
  (∀ i, 0 ≤ G i) ∧ (∀ i, incidence (G i) = incidence (F i)) ∧
  und (∑ i, G i) = und (∑ i, F i)

def URigid (F : I → Vector V) := ∀ G, URival F G → G = F

omit [Fintype V] [Fintype I] in
theorem und_apply (x : Vector V) (e : Arc V) : und x e = x e + x (revArc e) := rfl

omit [Fintype I] in
theorem supported_unique {p : Path V} (hp : p.Simple) {f : Vector V}
    (hf : 0 ≤ f) (hb : incidence f = incidence p.flow)
    (hu : ∀ e, 0 < f e → 0 < p.flow e) : f = p.flow := by
  have aux {g : Vector V} {r : ℝ} (hd : Decomp p.source p.target r g)
      (hs : ∀ e, 0 < g e → 0 < p.flow e) : g = r • p.flow := by
    induction hd with
    | nil => simp
    | @add r b a g q ha hq hr ih =>
      have ho : q.Uses p.flow := fun e he => hs e
        (add_pos_of_nonneg_of_pos (hr.nonneg e) (mul_pos ha he))
      have he := ih fun e h => hs e (add_pos_of_pos_of_nonneg h
        (mul_nonneg ha.le (q.nonneg e)))
      rcases hq with ⟨rfl,h1,h2,h3⟩|⟨_,hc⟩
      · rw [he,Path.eq_of_uses hp (Path.simple_proper h3) h1 h2 ho,add_smul,mul_one]
      exact False.elim (Path.no_circuit hp hc ho)
  have h : IsFlow p.source p.target 1 f := ⟨zero_le_one,hf,by simp [hb]⟩
  simpa using aux (decompose h) hu

omit [Fintype V] [Fintype I] in
def doubleFlow (G : I → Vector V) : Bool × I → Vector V
  | (false,i) => G i
  | (true,i) => rev (G i)

omit [Fintype V] [Fintype I] in
theorem double_prescribed (P : I → Path V) :
    multiflow (both P) = doubleFlow (multiflow P) := by
  funext x
  rcases x with ⟨_|_,i⟩ <;> simp [multiflow,both,doubleFlow]

omit [Fintype V] in
theorem sum_double (G : I → Vector V) : ∑ j, doubleFlow G j = und (∑ i, G i) := by
  simp [Fintype.sum_prod_type,doubleFlow,und_eq,map_sum,add_comm,sum_add_distrib]

theorem rigid_to_undirected (h : Rigid (multiflow (both P))) : URigid (multiflow P) := by
  rw [double_prescribed] at h
  intro G hG
  have hr : Rival (doubleFlow (multiflow P)) (doubleFlow G) := by
    refine ⟨?_,?_,by rw [sum_double,sum_double,hG.2.2]⟩
    · rintro ⟨_|_,i⟩
      · exact hG.1 i
      · exact fun e => hG.1 i (revArc e)
    · rintro ⟨_|_,i⟩ <;> simp only [doubleFlow,incidence_rev,hG.2.1 i]
  exact funext fun i => congrFun (h _ hr) (false,i)

theorem undirected_to_rigid (hs : ∀ i, (P i).Simple) (h : URigid (multiflow P)) :
    Rigid (multiflow (both P)) := by
  rw [double_prescribed]
  intro G hG
  let A := fun i => G (false,i)
  let B := fun i => G (true,i)
  let H := fun i => (2:ℝ)⁻¹ • (A i + rev (B i))
  have hA (i : I) : 0 ≤ A i := hG.1 (false,i)
  have hB (i : I) : 0 ≤ B i := hG.1 (true,i)
  have hsum : (∑ i, A i) + ∑ i, B i = und (∑ i, multiflow P i) := by
    have he := hG.2.2
    rw [sum_double,Fintype.sum_prod_type] at he
    simpa [A,B,add_comm] using he
  have hr : URival (multiflow P) H := by
    refine ⟨fun i e => ?_,fun i => ?_,?_⟩
    · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)
        (add_nonneg (hA i e) (hB i (revArc e)))
    · have ha : incidence (A i) = incidence (multiflow P i) := hG.2.1 (false,i)
      have hb : incidence (B i) = incidence (rev (multiflow P i)) := hG.2.1 (true,i)
      unfold H
      rw [map_smul,map_add,ha,incidence_rev,hb,incidence_rev,neg_neg]
      module
    · unfold H
      rw [← smul_sum,sum_add_distrib,← map_sum,und_eq, map_smul,map_add,rev_rev]
      have hh := congrArg rev hsum
      rw [map_add,rev_und] at hh
      let X := ∑ i, A i
      let Y := ∑ i, B i
      calc
        _ = (2:ℝ)⁻¹ • ((X + Y) + (rev X + rev Y)) := by
          unfold X Y
          module
        _ = _ := by
          unfold X Y
          rw [hsum,hh]
          module
  have havg := h H hr
  have eqA (i : I) : A i = (P i).flow := by
    apply supported_unique (hs i) (hA i) (hG.2.1 (false,i))
    intro e he
    change 0 < multiflow P i e
    rw [← havg]
    exact mul_pos (by norm_num : (0:ℝ) < 2⁻¹) (add_pos_of_pos_of_nonneg he (hB i (revArc e)))
  have eqB (i : I) : B i = rev (multiflow P i) := by
    have he : (2:ℝ)⁻¹ • (A i + rev (B i)) = (P i).flow := congrFun havg i
    rw [eqA] at he
    have hb : rev (B i) = (P i).flow := by
      have he' := congrArg (fun x : Vector V => (2:ℝ) • x) he
      simp only [smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0),two_smul] at he'
      exact add_left_cancel he'
    exact congrArg rev hb
  funext j
  rcases j with ⟨_|_,i⟩
  · exact eqA i
  · exact eqB i

theorem undirected_3_5 (P : I → Path V) (hs : ∀ i, (P i).Simple)
    (hk : 2 ≤ Fintype.card I) : UndirectedStrong P ↔ URigid (multiflow P) := by
  rw [corollary_1_15]
  have hbs : ∀ j, (both P j).Simple := by
    rintro ⟨_|_,i⟩ <;> simp [both,hs]
  have hbk : 2 ≤ Fintype.card (Bool × I) := by simp; omega
  rw [theorem_3_5 _ hbs hbk]
  exact ⟨rigid_to_undirected,undirected_to_rigid hs⟩

end UniqueShortestPaths
