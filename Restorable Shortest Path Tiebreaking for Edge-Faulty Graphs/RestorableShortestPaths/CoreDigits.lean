import RestorableShortestPaths.CoreRestore

/-!
# Directed edge incidence and balanced ternary

An ordered list of undirected edges fixes an orientation and an ID per edge,
with the most significant digit at the head. A simple path contributes -1,
0 or 1 to each signed digit. This also covers the case where two paths use
the same undirected edge in opposite directions. The proof works for any
covering list, even with redundant entries.
-/

namespace RestorableShortestPaths

universe u

variable {V : Type u} {G : Graph V} {s t x y : V} {e a : Arc V} {p q E : Route V}

def Covers (G : Graph V) (E : Route V) : Prop :=
  ∀ {s t}, G.adj s t → ∃ e ∈ E, SameEdge e (s,t)

theorem Covers.without (h : Covers G E) (F : Route V) : Covers (G.without F) E :=
  fun hadj => h ((Graph.without_adj F).mp hadj).1

theorem mem_source (he : e ∈ p) (t : V) : e.1 ∈ vertices t p :=
  List.mem_append_left _ (List.mem_map_of_mem he)

theorem Walk.mem_target (hw : Walk G s t p) (he : e ∈ p) : e.2 ∈ vertices t p := by
  obtain ⟨a,b,rfl,_,_,hb⟩ := hw.cutArc he
  have hm := hb.start_mem
  simp only [vertices, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)

theorem simple_cons : Simple t (e :: p) ↔ e.1 ∉ vertices t p ∧ Simple t p :=
  List.nodup_cons

theorem Simple.nodup (hs : Simple t p) : p.Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons e p ih =>
    obtain ⟨h₁,h₂⟩ := simple_cons.mp hs
    exact List.nodup_cons.mpr ⟨fun h => h₁ (mem_source h _),ih h₂⟩

theorem Simple.no_reverse (hs : Simple t p) (hw : Walk G s t p) (he : e ∈ p) :
    e.swap ∉ p := by
  induction p generalizing s with
  | nil => exact List.not_mem_nil
  | cons a p ih =>
    obtain ⟨u,v⟩ := a
    obtain ⟨rfl,hadj,hp⟩ := hw.uncons
    obtain ⟨h₁,h₂⟩ := simple_cons.mp hs
    intro hr
    rcases List.mem_cons.mp he with rfl | he
    · rcases List.mem_cons.mp hr with hh | hh
      · exact G.loopless (x := s) (by
          have hvu : v = s := congrArg Prod.fst hh
          rw [hvu] at hadj
          exact hadj)
      · exact h₁ (hp.mem_target hh)
    · rcases List.mem_cons.mp hr with hh | hh
      · have h' := hp.mem_target he
        change e.swap.1 ∈ vertices t p at h'
        exact h₁ (hh ▸ h')
      · exact ih h₂ hp he hh

/-- Two simple directed paths with the same endpoints agree if all arcs
of the first occur in the second. No commutative edge-set model is assumed. -/
theorem Simple.eq_of_subset (hp : Simple t p) (hq : Simple t q) (hw : Walk G s t p)
    (hw' : Walk G s t q) (hsub : ∀ a ∈ p, a ∈ q) : p = q := by
  induction hw generalizing q with
  | nil =>
    cases hw' with
    | nil => rfl
    | cons _ _ => exact False.elim ((simple_cons.mp hq).1
        (List.mem_append_right _ List.mem_cons_self))
  | @cons s v t p ha htail ih =>
    have hm := hsub (s,v) List.mem_cons_self
    cases hw' with
    | nil => exact False.elim (List.not_mem_nil hm)
    | @cons _ w _ q hb htail' =>
      obtain ⟨h₁,h₂⟩ := simple_cons.mp hq
      obtain ⟨h₃,h₄⟩ := simple_cons.mp hp
      rcases List.mem_cons.mp hm with hh | hh
      · have hvw : v = w := congrArg Prod.snd hh
        subst w
        congr 1
        refine ih h₄ h₂ htail' ?_
        intro a hmem
        rcases List.mem_cons.mp (hsub a (List.mem_cons_of_mem _ hmem)) with rfl | h
        · exact False.elim (h₃ (mem_source hmem _))
        · exact h
      · exact False.elim (h₁ (mem_source hh _))

namespace Ternary

def scale (E : Route V) : Int := 3 ^ E.length

theorem scale_pos (E : Route V) : 0 < scale E := Int.pow_pos (by decide)

@[simp] theorem scale_nil : scale ([] : Route V) = 1 := rfl

theorem scale_cons : scale (e :: E) = scale E * 3 := Int.pow_succ _ _

variable [DecidableEq V]

def indicator (e a : Arc V) : Int := if a = e then 1 else 0

def direction (e a : Arc V) : Int := indicator e a - indicator e.swap a

def digit (e : Arc V) (p : Route V) : Int := cost (direction e) p

def delta : Route V → Arc V → Int
  | [], _ => 0
  | e :: E, a => scale E * direction e a + delta E a

def bias (E p : Route V) : Int := cost (delta E) p

def DigitsBounded (p : Route V) : Prop := ∀ e, -1 ≤ digit e p ∧ digit e p ≤ 1

theorem direction_swap (e a : Arc V) : direction e a.swap = -direction e a := by
  have hh : a.swap = e ↔ a = e.swap :=
    ⟨fun h => by rw [← h, Prod.swap_swap],fun h => by rw [h, Prod.swap_swap]⟩
  have hh' : a.swap = e.swap ↔ a = e :=
    ⟨fun h => by simpa using congrArg Prod.swap h,congrArg Prod.swap⟩
  simp only [direction,indicator,hh,hh']
  omega

theorem delta_swap (E : Route V) (a : Arc V) : delta E a.swap = -delta E a := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [delta,delta,direction_swap,ih,Int.mul_neg]
    omega

theorem anti (G : Graph V) (E : Route V) : Antisymmetric G (delta E) := by
  intro x y _
  change delta E (x,y) + delta E (x,y).swap = 0
  rw [delta_swap]
  omega

theorem count (e : Arc V) (hs : p.Nodup) :
    cost (indicator e) p = if e ∈ p then 1 else 0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hs
    rw [cost_cons, ih h₂]
    by_cases h : a = e
    · subst a
      simp [indicator,h₁]
    · simp [indicator,h,Ne.symm h]

theorem digit_eq (e : Arc V) (p : Route V) :
    digit e p = cost (indicator e) p - cost (indicator e.swap) p := by
  unfold digit
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [cost_cons, cost_cons, cost_cons, ih, direction]
    omega

theorem bounded (hs : p.Nodup) : DigitsBounded p := by
  intro e
  rw [digit_eq, count _ hs, count _ hs]
  split <;> split <;> omega

theorem digit_one (hs : Simple t p) (hw : Walk G s t p) (hm : e ∈ p) : digit e p = 1 := by
  rw [digit_eq, count _ hs.nodup, count _ hs.nodup]
  simp [hm,hs.no_reverse hw hm]

theorem mem_digit_one (hs : p.Nodup) (hd : digit e p = 1) : e ∈ p := by
  rw [digit_eq, count _ hs, count _ hs] at hd
  split at hd
  · assumption
  · split at hd <;> omega

theorem digit_swap (e : Arc V) (p : Route V) : digit e.swap p = -digit e p := by
  rw [digit_eq, digit_eq, Prod.swap_swap]
  omega

@[simp] theorem bias_nil : bias ([] : Route V) p = 0 := by
  unfold bias
  induction p with
  | nil => rfl
  | cons a p ih => rw [cost_cons, delta, ih]; rfl

theorem bias_cons : bias (e :: E) p = scale E * digit e p + bias E p := by
  unfold bias digit
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [cost_cons, cost_cons, cost_cons, ih, delta, Int.mul_add]
    omega

/-- In scaled units the absolute change is at most (3^m - 1) / 2. -/
theorem bias_bound (E : Route V) (hp : DigitsBounded p) :
    -scale E < 2 * bias E p ∧ 2 * bias E p < scale E := by
  induction E with
  | nil => simp
  | cons e E ih =>
    have hb := scale_pos E
    have hlo := Int.mul_le_mul_of_nonneg_left (hp e).1 (Int.le_of_lt hb)
    have hhi := Int.mul_le_mul_of_nonneg_left (hp e).2 (Int.le_of_lt hb)
    rw [Int.mul_neg_one] at hlo
    rw [Int.mul_one] at hhi
    rw [bias_cons,scale_cons]
    omega

theorem positive (E : Route V) (a : Arc V) : 0 < perturbed (scale E) (delta E) a := by
  have hh := bias_bound E (bounded (p := [a]) (by simp))
  rw [bias, cost_single] at hh
  unfold perturbed
  omega

/-- At the largest differing signed digit all less significant changes
combined are too small to reverse the comparison. -/
theorem dominance (E : Route V) (hp : DigitsBounded p) (hq : DigitsBounded q)
    (hlt : digit e p < digit e q) : bias (e :: E) p < bias (e :: E) q := by
  have hp' := bias_bound E hp
  have hq' := bias_bound E hq
  have hmul := Int.mul_le_mul_of_nonneg_left (a := digit e p + 1)
    (b := digit e q) (by omega) (Int.le_of_lt (scale_pos E))
  rw [Int.mul_add,Int.mul_one] at hmul
  rw [bias_cons,bias_cons]
  omega

theorem digits_eq (hp : DigitsBounded p) (hq : DigitsBounded q) (heq : bias E p = bias E q) :
    ∀ a ∈ E, digit a p = digit a q := by
  induction E with
  | nil => simp
  | cons e E ih =>
    have h₁ : ¬ digit e p < digit e q := fun h => Int.ne_of_lt (dominance E hp hq h) heq
    have h₂ : ¬ digit e q < digit e p := fun h => Int.ne_of_lt (dominance E hq hp h) heq.symm
    have hd : digit e p = digit e q := by omega
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hd
    · rw [bias_cons,bias_cons,hd] at heq
      exact ih (by omega) a ha

theorem injective (hE : Covers G E) (hp : Simple t p) (hq : Simple t q)
    (hw : Walk G s t p) (hw' : Walk G s t q) (heq : bias E p = bias E q) : p = q := by
  have hd := digits_eq (bounded hp.nodup) (bounded hq.nodup) heq
  apply hp.eq_of_subset hq hw hw'
  intro a hm
  obtain ⟨e,he,hs⟩ := hE (hw.mem_adj hm)
  have hda : digit a p = digit a q := by
    change a = e ∨ a = e.swap at hs
    rcases hs with rfl | rfl
    · exact hd a he
    · rw [digit_swap, digit_swap, hd e he]
  exact mem_digit_one hq.nodup (hda ▸ digit_one hp hw hm)

end Ternary

end RestorableShortestPaths
