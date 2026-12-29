import BodwinFlics.Weighted
import BodwinFlics.Spanning

/-! The exact real-girth variant in Corollary 8, distinct from the
strict-bound variant. Exhibit a realized noninteger girth so feasibility
does not depend on a convention about empty classes of graphs. -/
namespace BodwinFlics
open SimpleGraph LightSpanners

def Exact {n : ℕ} (X : Input n) (g : ℝ) : Prop :=
  (∀ a (p : X.G.Walk a a) (hp : p.IsCycle), g ≤ normalizedCycleWeight X.w p hp) ∧
  ∃ (a : Fin n) (p : X.G.Walk a a) (hp : p.IsCycle), normalizedCycleWeight X.w p hp = g

def ExactMax (n : ℕ) (g : ℝ) : Prop :=
  ∃ Y : Input n, UnitWeight Y ∧ Exact Y g ∧
    ∀ X : Input n, Exact X g → X.ratio X.G ≤ Y.ratio Y.G

theorem exact_unit_integral {n : ℕ} (X : Input n) {g : ℝ} (hu : UnitWeight X) (hg : Exact X g) :
    ∃ t : ℕ, g = t := by
  obtain ⟨a,p,hp,he⟩ := hg.2
  refine ⟨p.length,?_⟩
  have hu' : X.w = fun _ => 1 := funext hu
  rw [hu',unit_cycle] at he
  exact he.symm

section Example
variable {V : Type*} [DecidableEq V]

def doubleOne (e d : Sym2 V) : ℝ := if d = e then 2 else 1

theorem doubleOne_weight {G : SimpleGraph V} {u v : V} (e : Sym2 V)
    (p : G.Walk u v) (hp : p.IsTrail) :
    walkWeight (doubleOne e) p = (p.length:ℝ) + if e ∈ p.edges then 1 else 0 := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    have hne : s(x,y) ∉ p.edges := (List.nodup_cons.mp hp.edges_nodup).1
    rw [walkWeight_cons,ih hp.of_cons, Walk.edges_cons,Walk.length_cons]
    by_cases he : e = s(x,y)
    · subst e
      simp [doubleOne,hne]
      ring
    · simp [doubleOne,he,Ne.symm he]
      ring

theorem doubleOne_pos (e d : Sym2 V) : 0 < doubleOne e d := by
  unfold doubleOne
  split <;> norm_num

end Example

/-- A single doubled edge on the eight-cycle gives normalized weight 9/2. -/
theorem exact_nine_halves : ∃ X : Input 8, Exact X (9/2) := by
  let p := cycleGraph.cycle (n := 5)
  have hp : p.IsCycle := cycleGraph.isCycle_cycle
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ (cycle_edges_nonempty p hp)
  let G := cycleGraph 8
  have hconn : G.Connected := cycleGraph_connected (n := 7)
  obtain ⟨_,_,_,T,_,hT⟩ := greedyOutput_preliminaries G (doubleOne e) 1 le_rfl
    (fun d => (doubleOne_pos e d).le) hconn
  let X : Input 8 := ⟨G,doubleOne e,doubleOne_pos e,T,hT⟩
  refine ⟨X,?_,0,p,hp,?_⟩
  · intro a q hq
    change 9/2 ≤ normalizedCycleWeight (doubleOne e) q hq
    unfold normalizedCycleWeight
    apply (le_div_iff₀ (cycleMaxWeight_pos (fun d _ => doubleOne_pos e d) q hq)).mpr
    have hlen : (8:ℝ) ≤ q.length := by
      exact_mod_cast (spanning_length (N := 8) (by omega) q hq)
    obtain ⟨d,hd,hmax⟩ := (cycleMaxWeight_spec (doubleOne e) q hq).1
    rw [hmax,doubleOne_weight e q hq.isTrail]
    by_cases hde : d = e
    · subst d
      simp only [hd, ↓reduceIte]
      norm_num [doubleOne]
      linarith
    · have hweight : doubleOne e d = 1 := by simp [doubleOne,hde]
      rw [hweight]
      split <;> linarith
  · change normalizedCycleWeight (doubleOne e) p hp = 9/2
    have hm : cycleMaxWeight (doubleOne e) p hp = 2 := by
      obtain ⟨⟨d,_,hd⟩,hub⟩ := cycleMaxWeight_spec (doubleOne e) p hp
      have h := hub e he
      rw [hd] at h ⊢
      simp only [doubleOne, ↓reduceIte] at h ⊢
      by_cases hd' : d = e
      · simp [hd']
      · simp [hd'] at h
    unfold normalizedCycleWeight
    rw [hm,doubleOne_weight e p hp.isTrail]
    have hl : p.length = 8 := cycleGraph.length_cycle
    norm_num [hl,he]

theorem corollary8_nonintegral : (∃ X : Input 8, Exact X (9/2)) ∧ ¬ ExactMax 8 (9/2) := by
  refine ⟨exact_nine_halves,?_⟩
  rintro ⟨X,hu,hg,_⟩
  obtain ⟨t,ht⟩ := exact_unit_integral X hu hg
  have hlo : 4 < t := by exact_mod_cast (by linarith : (4:ℝ) < t)
  have hhi : t < 5 := by exact_mod_cast (by linarith : (t:ℝ) < 5)
  omega

end BodwinFlics
