import RestorableShortestPaths.SamplingChecks

/-! Unordered edge incidence suffices for simple paths with fixed ordered
endpoints. This supplies the path-domain qualification needed for the
unsigned isolation lemma and supports symmetric tie breaking. -/
namespace RestorableShortestPaths

universe u
variable {V : Type u} {G : Graph V} {s t : V} {p q : Route V}

def edgeFamily (p : Route V) : Set (Sym2 V) := {e | ∃ a ∈ p, undirected a=e}

private theorem source_or_target {a b : Arc V} (eq : undirected a=undirected b) :
    a.1=b.1 ∨ a.1=b.2 := by
  rcases undirected_eq.mp eq with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem Simple.eq_of_edgeFamily_subset (hp : Simple t p) (hq : Simple t q)
    (hw : Walk G s t p) (hw' : Walk G s t q) (hsub : edgeFamily p ⊆ edgeFamily q) : p=q := by
  induction hw generalizing q with
  | nil =>
    cases hw' with
    | nil => rfl
    | cons ha htail => exact False.elim ((simple_cons.mp hq).1
        (List.mem_append_right _ List.mem_cons_self))
  | @cons s v t p ha htail ih =>
    obtain ⟨a,hm,eq⟩ := hsub (show undirected (s,v) ∈ _ from ⟨_,List.mem_cons_self,rfl⟩)
    cases hw' with
    | nil => exact False.elim (List.not_mem_nil hm)
    | @cons _ w _ q hb htail' =>
      obtain ⟨hn,hqs⟩ := simple_cons.mp hq
      obtain ⟨hn',hps⟩ := simple_cons.mp hp
      have hvw : v=w := by
        rcases List.mem_cons.mp hm with rfl|hm
        · rcases undirected_eq.mp eq with he|he
          · exact congrArg Prod.snd he
          · have hvs : v=s := congrArg Prod.snd he
            exact False.elim (G.loopless (hvs ▸ ha))
        · rcases source_or_target eq.symm with h|h
          · exact False.elim (hn (h ▸ mem_source hm t))
          · exact False.elim (hn (h ▸ htail'.mem_target hm))
      subst w
      congr 1
      apply ih hps hqs htail'
      rintro e ⟨a,hm,he⟩
      obtain ⟨b,hb',eb⟩ := hsub (show e ∈ _ from ⟨a,List.mem_cons_of_mem _ hm,he⟩)
      rcases List.mem_cons.mp hb' with rfl|hb'
      · rcases source_or_target (eb.trans he.symm) with h|h
        · exact False.elim (hn' (h ▸ mem_source hm t))
        · exact False.elim (hn' (h ▸ htail.mem_target hm))
      · exact ⟨b,hb',eb⟩

namespace UnsignedPaths
open Isolation

noncomputable def incidence {m : ℕ} (edge : Fin m → Sym2 V) (p : Route V) : Vector m := by
  classical
  exact fun i => if edge i ∈ edgeFamily p then 2 else 1

def digit {R : ℕ} (i : Fin R) : ℤ := (i.val:ℤ)+1

noncomputable def weight {m R : ℕ} (edge : Fin m → Sym2 V) (a : Fin m → Fin R)
    (p : Route V) : ℤ := by
  classical
  exact ∑ i : Fin m, if edge i ∈ edgeFamily p then digit (a i) else 0

theorem score_weight {m R : ℕ} (edge : Fin m → Sym2 V) (a : Fin m → Fin R)
    (p : Route V) : score digit a (incidence edge p)=weight edge a p := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : edge i ∈ edgeFamily p <;> simp [incidence,coeff,hi]

private theorem edge_mem (H : SimpleGraph V) {x y : V} {r : Route V}
    (hw : Walk (Graph.ofSimpleGraph H) x y r) {a : Arc V} (ha : a ∈ r) :
    undirected a ∈ H.edgeSet := hw.mem_adj ha

theorem route_injective {m : ℕ} (H : SimpleGraph V) (e : Fin m ≃ H.edgeSet)
    {p q : Route V} (hp : Simple t p) (hq : Simple t q)
    (hw : Walk (Graph.ofSimpleGraph H) s t p) (hw' : Walk (Graph.ofSimpleGraph H) s t q)
    (eq : incidence (fun i => (e i).val) p = incidence (fun i => (e i).val) q) : p=q := by
  classical
  apply hp.eq_of_edgeFamily_subset hq hw hw'
  rintro z ⟨a,ha,rfl⟩
  let i := e.symm ⟨undirected a,edge_mem H hw ha⟩
  have hi : (e i).val = undirected a := by simp [i]
  have hm : (e i).val ∈ edgeFamily p := hi ▸ ⟨_,ha,rfl⟩
  have hv := congrFun eq i
  by_contra hn
  have hn' : (e i).val ∉ edgeFamily q := hi ▸ hn
  simp [incidence,hm,hn'] at hv

def MinimumPath {m R : ℕ} (P : Set (Route V)) (edge : Fin m → Sym2 V) (a : Fin m → Fin R)
    (p : Route V) : Prop := p ∈ P ∧ ∀ q ∈ P, weight edge a p ≤ weight edge a q

/-- Isolate paths whenever their undirected edge incidences distinguish them.
The exact count implies failure probability at most m/R for positive R.
This includes the m=0 case, before division, with a unique member. -/
theorem isolation {m R : ℕ} (P : Set (Route V)) (present : P.Nonempty)
    (edge : Fin m → Sym2 V) (inj : P.InjOn (incidence edge))
    [DecidablePred (fun a : Fin m → Fin R => ¬∃! p, MinimumPath P edge a p)] :
    (Finset.univ.filter (fun a : Fin m → Fin R => ¬∃! p, MinimumPath P edge a p)).card*R ≤ m*R^m := by
  classical
  let A := incidence edge '' P
  have pull (a : Fin m → Fin R) (h : ∃! v, Minimum A digit a v) : ∃! p, MinimumPath P edge a p := by
    obtain ⟨v,hv,only⟩ := h
    obtain ⟨p,hp,rfl⟩ := hv.1
    refine ⟨p,⟨hp,fun q hq => ?_⟩,?_⟩
    · simpa only [score_weight] using hv.2 _ ⟨q,hq,rfl⟩
    · intro q hq
      apply inj hq.1 hp
      apply only
      refine ⟨⟨q,hq.1,rfl⟩,?_⟩
      rintro _ ⟨r,hr,rfl⟩
      simpa only [score_weight] using hq.2 r hr
  cases m with
  | zero =>
    have good (a : Fin 0 → Fin R) : ∃! p, MinimumPath P edge a p := by
      apply pull
      obtain ⟨v,hv⟩ := present.image (incidence edge)
      refine ⟨v,⟨hv,?_⟩,fun w _ => Subsingleton.elim ..⟩
      intro w _
      rw [Subsingleton.elim w v]
    simp [good]
  | succ m =>
    have hi : Function.Injective (@digit R) := fun a b eq => Fin.ext (by
      unfold digit at eq; omega)
    have hu : ∀ v ∈ A, ∀ i, v i ≠ 0 := by
      rintro _ ⟨p,hp,rfl⟩ i
      by_cases h : edge i ∈ edgeFamily p <;> simp [incidence,h]
    have hh := SamplingChecks.nonempty_unsigned A (present.image _) digit hi hu
    rw [pow_succ R m,←Nat.mul_assoc]
    apply Nat.mul_le_mul_right R
    refine (Finset.card_le_card ?_).trans hh
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_filter.mp ha).2 (pull a h)⟩

/-- Theorem 21 on nonempty families of simple paths with fixed ordered
endpoints. Coordinates are in bijection with the actual undirected edges. -/
theorem theorem21 {m R : ℕ} (H : SimpleGraph V) (e : Fin m ≃ H.edgeSet)
    (P : Set (Route V)) (present : P.Nonempty)
    (hP : ∀ p ∈ P, Walk (Graph.ofSimpleGraph H) s t p ∧ Simple t p) :
    let edge := fun i => (e i).val
    let bad := fun a : Fin m → Fin R => ¬∃! p, MinimumPath P edge a p
    ∀ [DecidablePred bad], (Finset.univ.filter bad).card*R ≤ m*R^m := by
  intro edge bad _
  apply isolation P present edge
  intro p hp q hq eq
  exact route_injective H e (hP p hp).2 (hP q hq).2 (hP p hp).1 (hP q hq).1 eq

/-- With oriented path identities the two directions of a one-edge graph
tie for every possible edge weight. -/
theorem reverse_pair_obstruction {m R : ℕ} (edge : Fin m → Sym2 Bool)
    (a : Fin m → Fin R) :
    let p : Route Bool := [(false,true)]
    let q : Route Bool := [(true,false)]
    ¬∃! b, MinimumPath {p,q} edge a b := by
  intro p q
  have eq : edgeFamily p=edgeFamily q := by
    ext z
    simp [p,q,edgeFamily,undirected,Sym2.eq_swap]
  have hw : weight edge a p=weight edge a q := by
    classical
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : edge i ∈ edgeFamily p
    · have hq : edge i ∈ edgeFamily q := eq ▸ h
      simp [h,hq]
    · have hq : edge i ∉ edgeFamily q := eq ▸ h
      simp [h,hq]
  have hp : MinimumPath {p,q} edge a p := by
    refine ⟨by simp,?_⟩
    rintro b (rfl | h)
    · rfl
    · obtain rfl := Set.mem_singleton_iff.mp h; exact hw.le
  have hq : MinimumPath {p,q} edge a q := by
    refine ⟨by simp,?_⟩
    rintro b (rfl | h)
    · exact hw.ge
    · obtain rfl := Set.mem_singleton_iff.mp h; rfl
  rintro ⟨b,_,only⟩
  have h := (only p hp).trans (only q hq).symm
  simp [p,q] at h

end UnsignedPaths
end RestorableShortestPaths
