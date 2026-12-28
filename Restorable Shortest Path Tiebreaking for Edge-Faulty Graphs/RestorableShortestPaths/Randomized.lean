import RestorableShortestPaths.Isolation
import RestorableShortestPaths.CoreIncidence
import RestorableShortestPaths.CoreReal

namespace RestorableShortestPaths.Randomized

open Isolation

private theorem sameEdge_iff {V : Type*} {a b c : Arc V} (hab : SameEdge a b) :
    SameEdge a c ↔ SameEdge b c := by
  rcases hab with rfl | rfl
  · rfl
  · simp only [SameEdge, Prod.swap_swap]; exact or_comm

private theorem graph_ext {V : Type*} {G H : Graph V}
    (h : ∀ s t, G.adj s t ↔ H.adj s t) : G = H := by
  cases G; cases H
  congr
  funext s t
  exact propext (h s t)

variable {n m f : ℕ} {G : Graph (Fin n)} {edge : Fin m → Arc (Fin n)}

def faultRoute (F : Faults m f) (edge : Fin m → Arc (Fin n)) : Route (Fin n) :=
  (F.val.sort (· ≤ ·)).map edge

/-- Every valid fault list of bounded length has a trial with exactly the
same surviving graph. Duplicate and reversed presentations are harmless. -/
theorem fault_trial (he : Incidence.Cover G edge) (F : Route (Fin n)) (hv : Valid G F)
    (hf : F.length ≤ f) : ∃ U : Faults m f, G.without F = G.without (faultRoute U edge) := by
  classical
  have pick (a : {a // a ∈ F}) := he (hv a.val a.property)
  let ids := F.attach.map (fun a => (pick a).choose)
  let U : Faults m f := ⟨ids.toFinset, ids.toFinset_card_le.trans (by simpa [ids] using hf)⟩
  refine ⟨U, graph_ext fun u v => ?_⟩
  simp only [Graph.without_adj, faultRoute, List.mem_map, Finset.mem_sort,
    and_congr_right_iff, forall_exists_index, and_imp]
  intro _
  constructor
  · intro h a j hj heq
    subst a
    obtain ⟨i,_,hij⟩ := List.mem_map.mp (List.mem_toFinset.mp hj : j ∈ ids)
    subst j
    exact fun hbad => h i.val i.property ((sameEdge_iff (pick i).choose_spec).mp hbad)
  · intro h a ha hbad
    let i : {a // a ∈ F} := ⟨a,ha⟩
    have hj : (pick i).choose ∈ U.val := List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨i,List.mem_attach _ _,rfl⟩)
    exact h _ (pick i).choose hj rfl ((sameEdge_iff (pick i).choose_spec).mpr hbad)

def families (G : Graph (Fin n)) (edge : Fin m → Arc (Fin n)) (f : ℕ) :
    Trial n m f → Set (Vector m) :=
  fun (s,t,U) => Incidence.paths (G.without (faultRoute U edge)) edge s t

/-- The discrete sampler outputs one bounded natural for each oriented edge
record. Every realization is an antisymmetric rational perturbation after
division by the common positive denominator. -/
def denominator (m R : ℕ) : ℤ := 2*(m : ℤ)*R+1

def rawLabel {R : ℕ} (a : Fin m → Fin R) (i : Fin m) : ℤ := (a i).val

def numerator {R : ℕ} (edge : Fin m → Arc (Fin n)) (a : Fin m → Fin R) :=
  Incidence.delta edge (rawLabel a)

theorem good_weight_at_scale {R : ℕ} {B : ℤ} (hB : 2*(m : ℤ)*R < B) (he : Incidence.Cover G edge) (a : Fin m → Fin R)
    (hgood : ¬AnyTie (families G edge f) (fun x : Fin R => (x.val : ℤ)) a) :
    ATW G f B (numerator edge a) := by
  refine ⟨Incidence.anti _ _ _, fun F hv hf s t hr => ?_⟩
  obtain ⟨U,hU⟩ := fault_trial he F hv hf
  apply Incidence.opt_if_unique (he.without F) (W := (R : ℤ)) (by omega)
  · intro i; have := (a i).isLt; unfold rawLabel; omega
  · exact hB
  · exact hr
  · intro x y hx hy
    by_contra hne
    apply hgood
    refine ⟨(s,t,U),x,y,?_,?_,hne⟩
    all_goals
      simp only [families, ← hU]
      first | exact hx | exact hy

/-- Exact failure count for the graph construction, for arbitrary (including
disconnected) simple graphs given a covering list with the simple-graph
edge bound. The denominator normalizes its weights to base one. -/
theorem cor22_graph_bound {R c : ℕ} (he : Incidence.Cover G edge)
    (hn : 2 ≤ n) (hm : 2*m ≤ n*(n-1)) (hR : 2*n^(2*f+4+c) ≤ R) :
    let bad := fun a : Fin m → Fin R =>
      ¬ATW G f (1 : ℝ) (normalize (denominator m R) (numerator edge a))
    ∀ [DecidablePred bad], (Finset.univ.filter bad).card * n^c ≤ R^m := by
  intro bad _
  classical
  let enc := fun x : Fin R => (x.val : ℤ)
  have hi : Function.Injective enc := fun x y h => Fin.ext (by simpa [enc] using h)
  apply le_trans _ (inverse_polynomial_failure (families G edge f) enc hi hn hm hR)
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  by_contra h
  have hw := good_weight_at_scale (B := denominator m R) (by simp [denominator]) he a h
  apply ha
  apply hw.normalize
  unfold denominator
  positivity

/-- An f longer than the edge list gives no additional sets of faults. -/
theorem good_weight_capped {R : ℕ} {B : ℤ} (hB : 2*(m : ℤ)*R < B)
    (he : Incidence.Cover G edge) (a : Fin m → Fin R)
    (hgood : ¬AnyTie (families G edge (min f m)) (fun x : Fin R => (x.val : ℤ)) a) :
    ATW G f B (numerator edge a) := by
  refine ⟨Incidence.anti _ _ _, fun F hv hf s t hr => ?_⟩
  obtain ⟨U,hU⟩ := fault_trial he F hv hf
  let H : Faults m (min f m) := ⟨U.val,le_min U.property (by simpa using U.val.card_le_univ)⟩
  apply Incidence.opt_if_unique (he.without F) (W := (R : ℤ)) (by omega)
  · intro i; have := (a i).isLt; unfold rawLabel; omega
  · exact hB
  · exact hr
  · intro x y hx hy
    by_contra hne
    apply hgood
    refine ⟨(s,t,H),x,y,?_,?_,hne⟩
    all_goals
      simp only [families,show faultRoute H edge = faultRoute U edge from rfl,← hU]
      first | exact hx | exact hy

def drawBits (n m f c : ℕ) := 1 + (2 * min f m + 4 + c) * (n.log2+1)
def shiftBits (n m f c : ℕ) := drawBits n m f c + (m.log2+1) + 1

theorem draw_space (n m f c : ℕ) :
    2*n^(2*min f m+4+c) ≤ 2^(drawBits n m f c) := by
  unfold drawBits
  rw [pow_add 2 1, pow_one, Nat.mul_comm (2*min f m+4+c) _,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _)

theorem shift_large (n m f c : ℕ) :
    2*(m : ℤ)*(2^(drawBits n m f c) : ℕ) < (2 : ℤ)^shiftBits n m f c := by
  have hm : (m : ℤ) < 2^(m.log2+1) := by exact_mod_cast (@Nat.lt_log2_self m)
  have hb : (0 : ℤ) < 2^(drawBits n m f c) := by positivity
  rw [shiftBits, pow_succ, pow_add]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  nlinarith [mul_lt_mul_of_pos_right hm hb]

/-- c controls the high-probability guarantee. The input randomness consists
of exactly m independent B-bit words. The output row is its sampled unsigned
word with the common binary shift, and the reverse row has opposite sign. -/
theorem cor22_fixed_bits (c : ℕ) (he : Incidence.Cover G edge) (hn : 2 ≤ n)
    (hm : 2*m ≤ n*(n-1)) :
    let R := 2^(drawBits n m f c)
    let bad := fun a : Fin m → Fin R =>
      ¬ATW G f (1 : ℝ) (normalize ((2 : ℤ)^shiftBits n m f c) (numerator edge a))
    ∀ [DecidablePred bad], (Finset.univ.filter bad).card * n^c ≤ R^m := by
  intro R bad _
  classical
  let enc := fun x : Fin R => (x.val : ℤ)
  have hi : Function.Injective enc := fun x y h => Fin.ext (by simpa [enc] using h)
  apply le_trans _ (inverse_polynomial_failure (families G edge (min f m)) enc hi hn hm (draw_space ..))
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  by_contra h
  exact ha ((good_weight_capped (shift_large n m f c) he a h).normalize (by positivity))

end RestorableShortestPaths.Randomized
