import Mathlib.Data.Fintype.Lattice
import RestorableShortestPaths.Sampler

/-! Output semantics of the sampled table and existence in the unsigned isolation lemma.
Promoted from the independent consumer checks of commit 8b2f274. -/
namespace RestorableShortestPaths.SamplingChecks
open RestorableShortestPaths Binary
variable {V : Type*} [DecidableEq V] {G : Graph V} {E : Route V}
  {a : Arc V} {rows : List Bits} {b : Bits}

private theorem zeroTerm {e : Arc V} (h : ¬ SameEdge e a) : Ternary.direction e a = 0 := by
  have he : a ≠ e := fun k => h (.inl k)
  have hr : a ≠ e.swap := fun k => h (.inr k)
  simp [Ternary.direction, Ternary.indicator, he, hr]

private theorem absent (h : ∀ e ∈ E, ¬ SameEdge e a) :
    (Table.mk [] rows).eval E a = 0 := by
  unfold Table.eval
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨⟨e,z⟩,he,rfl⟩ := List.mem_map.mp hv
  have he' : e ∈ E := List.of_mem_zip he |>.1
  simp [zeroTerm (h e he')]

theorem forward (hv : Valid G E) (hu : E.Pairwise (fun x y => ¬ SameEdge x y))
    (h : (a,b) ∈ E.zip rows) :
    (Table.mk [] rows).eval E a = (value b : ℤ) := by
  induction E generalizing rows with
  | nil => simp at h
  | cons e E ih =>
    cases rows with
    | nil => simp at h
    | cons z rows =>
      obtain ⟨he,ht⟩ := List.pairwise_cons.mp hu
      rw [List.zip_cons_cons] at h
      change ((value z : ℤ) * Ternary.direction e a) + (Table.mk [] rows).eval E a = _
      rcases List.mem_cons.mp h with hh | hh
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
        have ha := hv a List.mem_cons_self
        have hn : a ≠ a.swap := fun h => G.loopless ((show a.1 = a.2 from congrArg Prod.fst h) ▸ ha)
        rw [absent (fun x hx h => he x hx (sameEdge_symm h))]
        simp [Ternary.direction,Ternary.indicator,hn]
      · rw [zeroTerm (he a (List.of_mem_zip hh).1),mul_zero,zero_add]
        exact ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) ht hh

theorem reverse (t : Table) (E : Route V) (a : Arc V) : t.eval E a.swap = -t.eval E a := by
  unfold Table.eval
  generalize E.zip t.nums = pairs
  induction pairs with
  | nil => simp
  | cons x pairs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,Ternary.direction_swap,mul_neg,neg_add]

open Randomized
theorem emitted_field {n f c : ℕ} (H : SimpleGraph (Fin n)) [Fintype H.edgeSet]
    (L : Route (Fin n)) (hp : Presentation (Graph.ofSimpleGraph H) L)
    (hn : 2 ≤ n) (hf : 1 ≤ f)
    (tape : Fin L.length → Fin (drawBits n L.length f c) → Bool) :
    let out := sampleTable (shiftBits n L.length f c) tape
    let r := normalize (value out.den) (out.eval L)
    0 < value out.den ∧ ∀ a ∈ L, ∃ z, (a,z) ∈ L.zip out.nums ∧
      1 + z.length + out.den.length ≤ (40+4*c)*f*n.log2 ∧
      r a = (value z : ℝ) / (value out.den : ℝ) ∧ r a.swap = -r a := by
  intro out r
  have hm : 2*L.length ≤ n*(n-1) := by
    have h := H.card_edgeFinset_le_card_choose_two
    rw [← hp.size,Fintype.card_fin,Nat.choose_two_right] at h
    omega
  refine ⟨by simp [out,sampleTable,power_value],?_⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  let z := List.ofFn (tape ⟨i,hi⟩)
  have hz : (L[i],z) ∈ L.zip out.nums := by
    apply List.mem_iff_getElem.mpr
    refine ⟨i,by simp [out,sampleTable,hi],?_⟩
    simp [out,sampleTable,List.getElem_zip,z]
  have value_eq : out.eval L L[i] = (value z : ℤ) := forward hp.valid hp.unique hz
  refine ⟨z,hz,?_,?_⟩
  · simpa [z,out,sampleTable,powerBits] using Randomized.row_bits (c := c) hn hf hm
  · simp [r,normalize,reverse,value_eq,neg_div]

open Isolation

theorem nonempty_unsigned {m R : ℕ} (A : Set (Vector (m+1))) (ha : A.Nonempty)
    (enc : Fin R → ℤ) (hi : Function.Injective enc)
    (hu : ∀ p ∈ A, ∀ i, p i ≠ 0)
    [DecidablePred (fun a => ¬ ∃! p, Minimum A enc a p)] :
    (Finset.univ.filter (fun a => ¬ ∃! p, Minimum A enc a p)).card ≤ (m+1)*R^m := by
  classical
  apply le_trans _ (unsigned_isolation A enc hi hu)
  apply Finset.card_le_card
  intro a hb
  have hn := (Finset.mem_filter.mp hb).2
  have : Nonempty {p // p ∈ A} := ⟨⟨ha.choose,ha.choose_spec⟩⟩
  obtain ⟨x,hx⟩ := Finite.exists_min (fun p : {p // p ∈ A} => Isolation.score enc a p.1)
  have hx' : Minimum A enc a x := ⟨x.2,fun p hp => hx ⟨p,hp⟩⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  by_contra h
  exact hn ⟨x,hx',fun y hy => Classical.byContradiction fun hne => h ⟨y,x,hy,hx',hne⟩⟩

theorem trivial_graph_tapes {n : ℕ} (hn : n ≤ 1) (G : Graph (Fin n)) (f d b : ℕ)
    (coin : Fin 0 → Fin b → Bool) :
    ATW G f (1:ℝ) (normalize (value (sampleTable d coin).den) ((sampleTable d coin).eval ([] : Route (Fin n)))) := by
  have hc : Covers G [] := by
    intro s t h
    have hst : s = t := Fin.ext (by omega)
    exact (G.loopless (hst ▸ h)).elim
  have h := (Ternary.atw hc f).normalize (Ternary.scale_pos _)
  have hz : normalize (value (sampleTable d coin).den) ((sampleTable d coin).eval ([] : Route (Fin n))) =
      normalize (Ternary.scale ([] : Route (Fin n))) (Ternary.delta ([] : Route (Fin n))) := by
    funext a
    simp [normalize,Table.eval,Ternary.delta]
  exact hz.symm ▸ h

end RestorableShortestPaths.SamplingChecks
