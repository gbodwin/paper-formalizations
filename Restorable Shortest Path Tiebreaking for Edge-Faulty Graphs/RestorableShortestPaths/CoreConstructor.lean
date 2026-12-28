import RestorableShortestPaths.Core
import RestorableShortestPaths.CoreMachine

/-!
# Deterministic polynomial construction (Theorem 23)

The input convention is the usual edge list: one oriented record per
undirected edge. Record orientation fixes the positive sign. The computation
only uses record order. It need not inspect, compare, or sort vertex IDs.
The decoded output, including the actual binary denominator and every
numerator in its input position, is related to the ternary construction.
-/

namespace RestorableShortestPaths

universe u

variable {V : Type u} {G : Graph V} {E : Route V} {a e : Arc V}

/-- A presentation contains all and only graph edges, exactly once modulo
orientation. Consequently the input record count is the undirected m. -/
structure Presentation (G : Graph V) (E : Route V) : Prop where
  valid : Valid G E
  cover : Covers G E
  unique : E.Pairwise (fun a b => ¬ SameEdge a b)

theorem sameEdge_symm (h : SameEdge a e) : SameEdge e a := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Prod.swap_swap _).symm

theorem sameEdge_trans {b : Arc V} (he : SameEdge a e) (hb : SameEdge e b) : SameEdge a b := by
  rcases hb with rfl | rfl
  · exact he
  · exact (sameEdge_swap _ _).mpr he

theorem sameEdge_adj (h : SameEdge a e) (ha : G.adj a.1 a.2) : G.adj e.1 e.2 := by
  rcases h with rfl | rfl
  · exact ha
  · exact G.symm ha

/-- Every finite-edge graph has a presentation, independently of the
constructor, which takes the graph in this standard input format. -/
theorem FiniteEdges.presentation (h : FiniteEdges G) : ∃ E, Presentation G E := by
  obtain ⟨L,hL⟩ := h
  have trim (L : Route V) :
      ∃ E, Valid G E ∧ E.Pairwise (fun a b => ¬ SameEdge a b) ∧
        ∀ e ∈ L, G.adj e.1 e.2 → ∃ a ∈ E, SameEdge a e := by
    induction L with
    | nil => exact ⟨[],by simp [Valid]⟩
    | cons e L ih =>
      obtain ⟨E,hv,hu,hcov⟩ := ih
      by_cases he : G.adj e.1 e.2 ∧ ∀ a ∈ E, ¬ SameEdge e a
      · refine ⟨e::E,hv.cons he.1,List.pairwise_cons.mpr ⟨he.2,hu⟩,?_⟩
        intro b hb hadj
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨_,List.mem_cons_self,Or.inl rfl⟩
        · obtain ⟨c,hc,hce⟩ := hcov b hb hadj
          exact ⟨c,List.mem_cons_of_mem _ hc,hce⟩
      · refine ⟨E,hv,hu,?_⟩
        intro b hb hadj
        rcases List.mem_cons.mp hb with rfl | hb
        · apply Classical.byContradiction
          intro hne
          exact he ⟨hadj,fun a ha hsame => hne ⟨a,ha,sameEdge_symm hsame⟩⟩
        · exact hcov b hb hadj
  obtain ⟨E,hv,hu,hcov⟩ := trim L
  refine ⟨E,hv,?_,hu⟩
  intro s t hadj
  obtain ⟨e,he,hse⟩ := hL hadj
  obtain ⟨a,ha,hsa⟩ := hcov e he (sameEdge_adj (sameEdge_symm hse) hadj)
  exact ⟨a,ha,sameEdge_trans hsa hse⟩

namespace Binary

/-- Serialization on fixed-width vertex identifiers. For correctness and
runtime the stronger statements for arbitrary opaque records suffice. -/
def records (code : V → Bits) (E : Route V) : List Bits :=
  E.map fun a => code a.1 ++ code a.2

@[simp] theorem records_length (code : V → Bits) (E : Route V) :
    (records code E).length = E.length := List.length_map _

theorem records_payload {code : V → Bits} {d : Nat} (hc : ∀ x, (code x).length = d)
    (E : Route V) : payload (records code E) = E.length * (2 * d) := by
  induction E with
  | nil => simp [payload,records]
  | cons a E ih =>
    change payload ((code a.1 ++ code a.2)::records code E) = _
    rw [payload, ih, List.length_append, hc, hc, List.length_cons,Nat.succ_mul E.length (2 * d)]
    omega

def construct (code : V → Bits) (E : Route V) : Table := build (records code E)

theorem constructor_time (code : V → Bits) (E : Route V) :
    Run (records code E) (construct code E)
      (payload (records code E) + E.length * E.length + 4 * E.length + 2) := by
  simpa only [construct,ticks,records_length] using run (records code E)

theorem fixed_width_time {code : V → Bits} {d : Nat} (hc : ∀ x, (code x).length = d)
    (E : Route V) : Run (records code E) (construct code E)
      (E.length * (2 * d) + E.length * E.length + 4 * E.length + 2) := by
  rw [← records_payload hc]
  exact constructor_time code E

theorem denominator (code : V → Bits) (E : Route V) :
    (value (construct code E).den : Int) = Ternary.scale E := by
  unfold construct Ternary.scale
  rw [den_value,records_length,Int.natCast_pow]
  rfl

theorem output_rows (code : V → Bits) (E : Route V) :
    (construct code E).nums.length = E.length := by simp [construct]

theorem numerator_for (code : V → Bits) (ha : a ∈ E) :
    ∃ b, (a,b) ∈ E.zip (construct code E).nums := by
  induction E with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons e E ih =>
    change ∃ b, (a,b) ∈ (e :: E).zip (build ((code e.1 ++ code e.2)::records code E)).nums
    rw [build_nums_cons,List.zip_cons_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_,List.mem_cons_self⟩
    · obtain ⟨b,hb⟩ := ih ha
      exact ⟨b,List.mem_cons_of_mem _ hb⟩

theorem row_bits (code : V → Bits) {b : Bits} (h : (a,b) ∈ E.zip (construct code E).nums) :
    1 + b.length + (construct code E).den.length ≤ 5 * E.length := by
  have hb : b ∈ (construct code E).nums := by
    obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_zip] at heq
    have hi' : i < (construct code E).nums.length := by rw [List.length_zip] at hi; omega
    rw [← show (construct code E).nums[i] = b from congrArg Prod.snd heq]
    exact List.getElem_mem _
  simpa only [construct,records_length] using row_space hb

variable [DecidableEq V]

/-- Evaluate the signed numerator of a table entry. The sum has only one
nonzero term for a graph edge in a valid presentation. -/
def Table.eval (out : Table) (E : Route V) (a : Arc V) : Int :=
  ((E.zip out.nums).map (fun z => (value z.2 : Int) * Ternary.direction z.1 a)).sum

theorem eval_eq (code : V → Bits) (E : Route V) :
    (construct code E).eval E = Ternary.delta E := by
  funext a
  induction E with
  | nil => rfl
  | cons e E ih =>
    unfold Table.eval at ih ⊢
    change (((e :: E).zip (build ((code e.1 ++ code e.2)::records code E)).nums).map _).sum = _
    rw [build_nums_cons,List.zip_cons_cons,List.map_cons,List.sum_cons,Ternary.delta]
    change (value (construct code E).den : Int) * Ternary.direction e a + _ = _
    rw [denominator,← ih]
    rfl

private theorem direction_zero (h : ¬ SameEdge e a) : Ternary.direction e a = 0 := by
  unfold SameEdge at h
  simp [Ternary.direction,Ternary.indicator,show a ≠ e from fun h' => h (Or.inl h'),
    show a ≠ e.swap from fun h' => h (Or.inr h')]

private theorem delta_zero (h : ∀ e ∈ E, ¬ SameEdge e a) : Ternary.delta E a = 0 := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨he,ht⟩ := List.forall_mem_cons.mp h
    rw [Ternary.delta,direction_zero he,ih ht,Int.mul_zero,Int.add_zero]

private theorem row_value (code : V → Bits) (hv : Valid G E)
    (hu : E.Pairwise (fun a b => ¬ SameEdge a b)) {b : Bits}
    (h : (a,b) ∈ E.zip (construct code E).nums) :
    a ∈ E ∧ Ternary.delta E a = (value b : Int) := by
  induction E with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons e E ih =>
    change (a,b) ∈ (e :: E).zip (build ((code e.1 ++ code e.2)::records code E)).nums at h
    rw [build_nums_cons,List.zip_cons_cons] at h
    obtain ⟨he,ht⟩ := List.pairwise_cons.mp hu
    rcases List.mem_cons.mp h with hh | hh
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      refine ⟨List.mem_cons_self,?_⟩
      have ha := hv a List.mem_cons_self
      have hne : a ≠ a.swap := fun hh =>
        G.loopless ((show a.1 = a.2 from congrArg Prod.fst hh) ▸ ha)
      have hd : Ternary.direction a a = 1 := by simp [Ternary.direction,Ternary.indicator,hne]
      have hz : Ternary.delta E a = 0 :=
        delta_zero (fun b hb hs => he b hb (sameEdge_symm hs))
      rw [Ternary.delta,hd,hz,Int.mul_one,Int.add_zero]
      exact (denominator code E).symm
    · obtain ⟨ha,hval⟩ := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) ht hh
      refine ⟨List.mem_cons_of_mem _ ha,?_⟩
      rw [Ternary.delta,direction_zero (he a ha),Int.mul_zero,Int.zero_add,hval]

theorem signed_row (code : V → Bits) (h : Presentation G E) {b : Bits}
    (hb : (a,b) ∈ E.zip (construct code E).nums) :
    (construct code E).eval E a = (value b : Int) ∧
    (construct code E).eval E a.swap = -(value b : Int) := by
  have hh := (row_value code h.valid h.unique hb).2
  rw [eval_eq,Ternary.delta_swap,hh]
  exact ⟨rfl,rfl⟩

/-- Theorem 23, binary outputs and exact execution cost. The signed
numerators and common denominator encode an antisymmetric perturbation
that works simultaneously at every fault budget. -/
theorem theorem23 (G : Graph V) (E : Route V) (h : Presentation G E) (code : V → Bits) :
    let out := construct code E
    let m := E.length
    let base := (value out.den : Int)
    Run (records code E) out (payload (records code E) + m * m + 4 * m + 2) ∧
    out.nums.length = m ∧ 0 < base ∧ Positive G (perturbed base (out.eval E)) ∧
    (∀ f, ATW G f base (out.eval E)) ∧
    ∀ a ∈ E, ∃ b, (a,b) ∈ E.zip out.nums ∧ 1 + b.length + out.den.length ≤ 5 * m ∧
      out.eval E a = (value b : Int) ∧ out.eval E a.swap = -(value b : Int) := by
  dsimp only
  refine ⟨constructor_time code E,output_rows code E,?_,?_,?_,?_⟩
  · rw [denominator]
    exact Ternary.scale_pos E
  · rw [denominator,eval_eq]
    exact fun _ => Ternary.positive E _
  · rw [denominator,eval_eq]
    exact Ternary.atw h.cover
  · intro a ha
    obtain ⟨b,hb⟩ := numerator_for code ha
    exact ⟨b,hb,row_bits code hb,signed_row code h hb⟩

end Binary

end RestorableShortestPaths
