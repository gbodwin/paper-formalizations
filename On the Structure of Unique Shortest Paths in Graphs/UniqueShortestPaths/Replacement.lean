import UniqueShortestPaths.Match
import UniqueShortestPaths.Sew
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.List.FinRange
import UniqueShortestPaths.Shadow
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.EquivFin
import UniqueShortestPaths.Trivial
import UniqueShortestPaths.Directed

/-! Lemma 4.3 construction. From a family of proper competitors
with no excess load, recover exact matching of all the arcs. -/
noncomputable section
namespace UniqueShortestPaths.Simplify
open Finset
open scoped Classical
variable {I V : Type*} {P Q : I → Path V}

theorem simple_bound {p : Path V} (hp : p.Simple) (e : Arc V) : p.flow e ≤ 1 := by
  induction p with
  | last => simp [Path.flow]
  | step a p ih =>
    obtain ⟨h,hs⟩ := List.nodup_cons.mp hp
    by_cases he : e.val = (a,p.source)
    · have h0 : p.flow e ≤ 0 := le_of_not_gt fun hh => h (by
        simpa [he] using Path.source_of_flow hh)
      simpa [Path.flow,edge_apply,he] using h0
    simpa [Path.flow,edge_apply,he] using ih hs

variable [Fintype I]

def total (P : I → Path V) := ∑ i, (P i).flow

variable {W : Type*} {π : V → W}

def admissible (π : V → W) (P Q : I → Path V) :=
  (∀ i, Change P i (Q i)) ∧ total Q ≤ total P ∧
    ∀ i, (Q i).relabel π ≠ (P i).relabel π

theorem nonneg (P : I → Path V) : 0 ≤ total P :=
  sum_nonneg fun i _ => (P i).nonneg

theorem value (P : I → Path V) (e : Arc V) :
    total P e = ↑(Fintype.card {d : Side P // label P d = e.val}) := by
  rw [label_card,total,Finset.sum_apply]

theorem one_le (P Q : I → Path V) (e : Arc V)
    (h : total Q e < total P e) : total Q e + 1 ≤ total P e := by
  rw [value,value] at h ⊢
  have ht := Nat.cast_lt.mp h
  exact_mod_cast (show _ + 1 ≤ _ from Nat.succ_le_of_lt ht)

theorem anchor (P Q : I → Path V) (hpp : ∀ i, (P i).Proper) (hc : ∀ i, Change P i (Q i))
    (he : total P ≠ total Q) (hle : total Q ≤ total P) :
    ∃ e : Arc V, total Q e < total P e ∧ ∃ i, e.val.1 ∈ (Q i).nodes := by
  by_contra hn
  have known (e : Arc V) (i : I) (hi : e.val.1 ∈ (Q i).nodes) :
      total P e ≤ total Q e :=
    le_of_not_gt fun h => hn ⟨e,h,i,hi⟩
  have trace (p : Path V) (hp : p.Proper) (h : ∃ i, p.source ∈ (Q i).nodes)
      (ht : p.flow ≤ total P) (e : Arc V) (hpos : 0 < p.flow e) : total P e ≤ total Q e := by
    induction p with
    | last => simp [Path.flow] at hpos
    | step a p ih =>
      obtain ⟨i,hi⟩ := h
      let d : Arc V := ⟨(a,p.source),hp.1⟩
      have hd := known d i hi
      have hz : 0 < total Q d := lt_of_lt_of_le (Path.flow_head hp.1) ((ht d).trans hd)
      by_cases hh : e.val = (a,p.source)
      · exact (show e = d from Subtype.ext hh).symm ▸ hd
      have hx : ∃ j, 0 < (Q j).flow d := by
        by_contra! h0
        rw [total,Finset.sum_apply] at hz
        exact hz.not_ge (sum_nonpos fun j _ => h0 j)
      obtain ⟨j,hj⟩ := hx
      exact ih hp.2 ⟨j,Path.flow_in hj⟩
        (le_trans (le_add_of_nonneg_left (edge_nonneg a p.source)) ht)
        (by simpa [Path.flow,edge_apply,hh] using hpos)
  apply he
  refine le_antisymm (fun e => ?_) hle
  by_cases h : ∃ i, 0 < (P i).flow e
  · obtain ⟨i,hi⟩ := h
    exact trace (P i) (hpp i) ⟨i,by rw [← (hc i).start];exact (Q i).source_mem⟩
        (single_le_sum (f := fun j => (P j).flow) (fun j _ => (P j).nonneg) (mem_univ i)) e hi
  push Not at h
  refine le_trans ?_ (nonneg Q e)
  rw [total,Finset.sum_apply]
  exact sum_nonpos fun i _ => h i

variable [Fintype V]

theorem cycle_at {e : Arc V} {f : Vector V}
    (hf : 0 ≤ f) (hz : incidence f = 0) (hp : 0 < f e)
    (hint : ∀ d, 0 < f d → 1 ≤ f d) :
    ∃ c : Path V, c.Circuit ∧ c.source = e.val.1 ∧ c.flow ≤ f := by
  let g := f - f e • edge e.val.1 e.val.2
  have hg : IsFlow e.val.2 e.val.1 (f e) g := by
    refine ⟨hp.le, fun d => ?_, ?_⟩
    · by_cases h : d = e
      · subst d
        simp [g, edge_apply]
      · simpa [g, edge_apply, ← Subtype.ext_iff, h] using (show 0 ≤ f d from hf d)
    · simp [g, hz]
      module
  obtain ⟨p, h1, h2, h3, h4⟩ := hg.reach hp
  refine ⟨.step e.val.1 p, ⟨_, _, rfl, h1.symm ▸ e.property, h2, h3⟩, rfl, ?_⟩
  intro d
  by_cases h : d = e
  · subst d
    have h0 : p.flow e = 0 := le_antisymm (le_of_not_gt fun h => by
      have := h4 e h
      simp [g,edge_apply] at this) (p.nonneg e)
    simpa [Path.flow,h1,edge_apply,h0] using hint e hp
  have hle : p.flow d ≤ f d := by
    by_cases h' : 0 < p.flow d
    · exact le_trans (simple_bound h3 d)
        (hint d (by simpa [g,edge_apply,← Subtype.ext_iff,h] using h4 d h'))
    exact (le_of_not_gt h').trans (hf d)
  simpa [Path.flow,h1,edge_apply,← Subtype.ext_iff,h] using hle

def size (P : I → Path V) := ∑ e : Arc V, Fintype.card {d : Side P // label P d = e.val}

theorem size_le (h : total Q ≤ total P) : size Q ≤ size P :=
  sum_le_sum fun e _ => Nat.cast_le (α := ℝ) |>.mp (by rw [← value,← value]; exact h e)

theorem improve (hs : ∀ i, ((P i).relabel π).Simple) (ha : admissible π P Q)
    (hn : total P ≠ total Q) : ∃ R, admissible π P R ∧ size Q < size R := by
  have simple (i : I) : (P i).Simple :=
    List.Nodup.of_map π (by rw [← Path.relabel_nodes]; exact hs i)
  obtain ⟨e,he,i,hi⟩ := anchor P Q (fun j => Path.simple_proper (simple j)) ha.1 hn ha.2.1
  let f := total P - total Q
  have hz : incidence f = 0 := by
    rw [show f = total P - total Q from rfl,map_sub,sub_eq_zero,total,total,map_sum,map_sum]
    exact sum_congr rfl fun j _ => by
      rw [Path.incidence_flow,Path.incidence_flow,(ha.1 j).start,(ha.1 j).finish]
  have hint (d : Arc V) (hd : 0 < f d) : 1 ≤ f d := by
    have hlt : total Q d < total P d := sub_pos.mp hd
    exact le_sub_iff_add_le.mpr ((add_comm _ _).le.trans (one_le P Q d hlt))
  obtain ⟨c,hc,heq,hcf⟩ := cycle_at (e := e) (f := f) (sub_nonneg.mpr ha.2.1) hz
    (sub_pos.mpr he) hint
  have cp : c.Proper ∧ c.target = c.source ∧ 1 < c.nodes.length ∧ ∃ d, 0 < c.flow d := by
    obtain ⟨a,p,rfl,hp,ht,hh⟩ := hc
    exact ⟨⟨hp,Path.simple_proper hh⟩,ht,by cases p <;> simp [Path.nodes],
      _,Path.flow_head hp⟩
  obtain ⟨r,rs,rt,rp,rf,_⟩ := Path.detour (ha.1 i).proper cp.1 cp.2.1 cp.2.2.1 (heq.symm ▸ hi)
  have hdif : r.relabel π ≠ (P i).relabel π := by
    intro eq
    have hr : r.Simple := List.Nodup.of_map π (by rw [← Path.relabel_nodes,eq]; exact hs i)
    apply Path.no_circuit hr hc
    intro d hd
    rw [rf,Pi.add_apply]
    exact add_pos_of_nonneg_of_pos ((Q i).nonneg d) hd
  have hr : Change P i r :=
    ⟨rs.trans (ha.1 i).start,rt.trans (ha.1 i).finish,rp,fun e => hdif (by rw [e])⟩
  let R := Function.update Q i r
  have ht : total R = total Q + c.flow := by
    have h : ∀ j, (R j).flow = (Q j).flow + if j = i then c.flow else 0 := by
      intro j
      by_cases e : j = i
      · subst j; simp [R,rf]
      simp [R,e]
    simp [total,h,sum_add_distrib]
  refine ⟨R,⟨?_,?_,?_⟩,?_⟩
  · intro j
    by_cases he : j = i
    · subst j; simpa [R] using hr
    simpa [R,he] using ha.1 j
  · rw [ht,add_comm]
    exact le_sub_iff_add_le.mp hcf
  · intro j
    by_cases he : j = i
    · subst j; simpa [R] using hdif
    simpa [R,he] using ha.2.2 j
  obtain ⟨d,hd⟩ := cp.2.2.2
  apply sum_lt_sum
  · intro a _
    apply (Nat.cast_le (α := ℝ)).mp
    rw [← value,← value,ht,Pi.add_apply]
    exact le_add_of_nonneg_right (c.nonneg a)
  · refine ⟨d,mem_univ _,(Nat.cast_lt (α := ℝ)).mp ?_⟩
    rw [← value,← value,ht,Pi.add_apply]
    exact lt_add_of_pos_right _ hd

theorem saturate {Q : I → Path V} (hs : ∀ i, ((P i).relabel π).Simple) (ha : admissible π P Q) :
    ∃ R, admissible π P R ∧ total P = total R := by
  by_cases he : total P = total Q
  · exact ⟨Q,ha,he⟩
  obtain ⟨R,hr,hlt⟩ := improve hs ha he
  exact saturate hs hr
termination_by size P - size Q
decreasing_by
  have := size_le hr.2.1
  omega

end UniqueShortestPaths.Simplify
end

/-! A positive integral circulation on the ordinary side matches of
a family with no proper nonempty predecessor-closed subfamily. -/
noncomputable section
namespace UniqueShortestPaths
open Finset
open scoped Classical

namespace Transport
variable {I D : Type*} [Fintype D]

def amount (a : D → I) (w : D → ℕ) (i : I) : ℕ :=
  ∑ d, if a d = i then w d else 0

def unit (e : D) : D → ℕ := fun d => if d = e then 1 else 0

theorem amount_unit (a : D → I) (e : D) (i : I) :
    amount a (unit e) i = if a e = i then 1 else 0 := by
  unfold amount
  rw [sum_eq_single e]
  · simp [unit]
  · intro d _ h
    simp [unit,h]
  · simp

theorem amount_add (a : D → I) (w u : D → ℕ) (i : I) :
    amount a (w+u) i = amount a w i + amount a u i := by
  simp [amount,ite_add_zero,sum_add_distrib]

theorem amount_sum (a : D → I) (w : D → D → ℕ) (i : I) :
    amount a (∑ e, w e) i = ∑ e, amount a (w e) i := by
  unfold amount
  rw [sum_comm (f := fun e d => if a d = i then w e d else 0)]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : a d = i <;> simp [h,Finset.sum_apply]

variable (a b : D → I)

def Irreducible : Prop :=
  ∀ A : Set I, A.Nonempty → (∀ d, b d ∈ A → a d ∈ A) → ∀ i, i ∈ A

def Route (x y : I) : Prop :=
  ∃ w : D → ℕ, ∀ i, amount a w i + (if y = i then 1 else 0) =
    amount b w i + (if x = i then 1 else 0)

theorem route (h : Irreducible a b) (x y : I) : Route a b x y := by
  let A := {i | Route a b i y}
  have hy : y ∈ A := ⟨0,by simp [amount]⟩
  refine h A ⟨y,hy⟩ ?_ x
  rintro d ⟨w,hw⟩
  refine ⟨w + unit d,fun i => ?_⟩
  rw [amount_add,amount_add,amount_unit,amount_unit]
  have := hw i
  omega

theorem positive (h : Irreducible a b) :
    ∃ w : D → ℕ, (∀ d, 0 < w d) ∧ ∀ i, amount a w i = amount b w i := by
  choose w hw using fun e => route a b h (b e) (a e)
  let v := fun e => w e + unit e
  refine ⟨∑ e, v e,?_,?_⟩
  · intro d
    rw [Finset.sum_apply]
    exact sum_pos' (fun e _ => Nat.zero_le _) ⟨d,mem_univ _,by simp [v,unit]⟩
  intro i
  rw [amount_sum,amount_sum]
  refine sum_congr rfl fun d _ => ?_
  unfold v
  rw [amount_add,amount_add,amount_unit,amount_unit]
  exact hw d i

end Transport

namespace Pairing
open Transport
variable {I V : Type*} [Fintype I] {P Q : I → Path V}

theorem heights (b : Pairing P Q)
    (h : Irreducible (fun d : Side P => d.1) (fun d => (b.matchSide d).1)) :
    ∃ w : Side P → ℕ, (∀ d, 0 < w d) ∧ ∀ i,
      (∑ j, w ⟨i,j⟩) = ∑ j, w (b.matchSide.symm ⟨i,j⟩) := by
  obtain ⟨w,hp,hw⟩ := positive _ _ h
  have group (R : I → Path V) (v : Side R → ℕ) (i : I) :
      amount (fun d : Side R => d.1) v i = ∑ j, v ⟨i,j⟩ := by
    unfold amount
    rw [Fintype.sum_sigma]
    rw [sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  refine ⟨w,hp,fun i => ?_⟩
  rw [← group P w i,hw,← group Q (fun d => w (b.matchSide.symm d)) i]
  unfold amount
  exact Fintype.sum_equiv b.matchSide _ _ (by intro d; simp)

end Pairing
end UniqueShortestPaths
end

/-! Lemma 4.3. Minimal face support gives strictly positive
increments with equal totals on each pair. -/
noncomputable section
namespace UniqueShortestPaths.Simplify
open scoped Classical
universe u
variable {I : Type u} {V : Type*} [Fintype I] {P Q : I → Path V}

def closedIn (b : Pairing P Q) (A : Set I) :=
  ∀ d : Side P, (b.matchSide d).1 ∈ A → d.1 ∈ A

theorem restrict_bound (b : Pairing P Q) (A : Set I) (ha : closedIn b A) :
    total (fun i : A => Q i.val) ≤ total (fun i : A => P i.val) := by
  intro e
  rw [value,value]
  let g := b.matchSide.symm
  have hg (d : Side Q) (h : d.1 ∈ A) : (g d).1 ∈ A :=
    ha _ (by simpa [g])
  let L := fun i : A => P i.val
  let R := fun i : A => Q i.val
  let j : Side R → Side L := fun d =>
    let t : Side Q := ⟨d.1.val,d.2⟩
    ⟨⟨(g t).1,hg t d.1.property⟩,(g t).2⟩
  have hj : Function.Injective j := by
    intro d t he
    apply (Pairing.cutEquiv Q A).injective
    apply Subtype.ext
    apply g.injective
    exact congrArg (fun x => (Pairing.cutEquiv P A x).val) he
  have hl (d : Side R) : label L (j d) = label R d := by
    let t : Side Q := ⟨d.1.val,d.2⟩
    change label P (g t) = label Q t
    simpa [g] using b.same (g t)
  exact Nat.cast_le.mpr (Fintype.card_le_of_injective
    (fun d : {d : Side R // label R d = e.val} =>
      (⟨j d.val,(hl _).trans d.property⟩ : {d : Side L // label L d = e.val}))
    (fun _ _ he => Subtype.ext (hj (congrArg Subtype.val he))))

variable {W : Type*} {π : V → W}

def feasible (π : V → W) (P : I → Path V) (A : Set I) :=
  ∃ (J : Type u) (_ : Fintype J) (_ : Nonempty J) (k : J ↪ I) (Q : J → Path V),
    Set.range k = A ∧ admissible π (P ∘ k) Q

variable [Fintype V] [Nonempty I]

theorem core (hs : ∀ i, ((P i).relabel π).Simple) (ha : admissible π P Q) :
    ∃ (J : Type u) (_ : Fintype J) (_ : Nonempty J) (k : J ↪ I) (R : J → Path V)
      (b : Pairing (P ∘ k) R),
      admissible π (P ∘ k) R ∧
      Transport.Irreducible (fun d : Side (P ∘ k) => d.1) (fun d => (b.matchSide d).1) := by
  let F := {A : Set I | feasible π P A}
  have hF : F.Nonempty := ⟨_,I,inferInstance,inferInstance,Function.Embedding.refl _,Q,rfl,ha⟩
  obtain ⟨A,hh,hmin⟩ := F.toFinite.exists_minimal hF
  obtain ⟨J,_,_,k,Q',rfl,hQ⟩ := hh
  obtain ⟨R,hR,he⟩ := saturate (fun j => hs (k j)) hQ
  obtain ⟨m,hm⟩ := match_occurrences (P := P ∘ k) (Q := R)
    (fun j => Path.simple_proper (List.Nodup.of_map π (by
      rw [← Path.relabel_nodes]; exact hs (k j)))) (fun j => (hR.1 j).proper) he
  let b : Pairing (P ∘ k) R :=
    ⟨fun i => (hR.1 i).start.symm,fun i => (hR.1 i).finish.symm,m,hm⟩
  refine ⟨J,inferInstance,inferInstance,k,R,b,hR,?_⟩
  intro B hB hclosed j
  let k' : B ↪ I := ⟨fun i => k i.val,k.injective.comp Subtype.val_injective⟩
  have hf : Set.range k' ∈ F :=
    ⟨B,inferInstance,hB.to_subtype,k',fun i => R i.val,rfl,
      ⟨fun i => ⟨(hR.1 i.val).start,(hR.1 i.val).finish,(hR.1 i.val).proper,(hR.1 i.val).different⟩,restrict_bound b B hclosed,fun i => hR.2.2 i.val⟩⟩
  have sub : Set.range k' ⊆ Set.range k := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩
  obtain ⟨i,hi⟩ := hmin hf sub (Set.mem_range_self j)
  exact (k.injective (show k i.val = k j from hi)) ▸ i.property

end UniqueShortestPaths.Simplify
end

/-! Part of the new construction for Lemma 4.3. Start a copy of
each matched pair on each sheet of a finite cyclic group. Give each
ordinary edge occurrence the same positive increment on both sides.
The matched face totals have to agree so the closing sides also match. -/
noncomputable section
namespace UniqueShortestPaths.Sheets
open Finset
open scoped Classical
variable {I V : Type*} {P Q : I → Path V} {n : ℕ} [NeZero n]

def height {m : ℕ} (w : Fin m → ℕ) (j : Fin (m+1)) :=
  ∑ k : Fin m, if k.val < j.val then w k else 0

theorem first {m : ℕ} (w : Fin m → ℕ) : height w 0 = 0 := by simp [height]

theorem last {m : ℕ} (w : Fin m → ℕ) : height w (Fin.last m) = ∑ k, w k := by
  simp [height]

theorem next {m : ℕ} (w : Fin m → ℕ) (j : Fin m) :
    height w j.succ = height w j.castSucc + w j := by
  have eq : ∀ k : Fin m, (if k.val < j.succ.val then w k else 0) =
      (if k.val < j.castSucc.val then w k else 0) + (if k = j then w k else 0) := by
    intro k
    by_cases he : k = j
    · subst k; simp
    simp only [he,ite_false,add_zero,Fin.val_succ,Fin.val_castSucc]
    have hn : k.val ≠ j.val := fun h => he (Fin.ext h)
    split <;> split <;> omega
  simp only [height,eq,sum_add_distrib]
  simp

theorem increasing {m : ℕ} {w : Fin m → ℕ} (hp : ∀ j, 0 < w j) :
    StrictMono (height w) := by
  intro a b hab
  let j : Fin m := ⟨a.val,by omega⟩
  apply sum_lt_sum
  · intro i _
    split <;> split <;> omega
  · refine ⟨j,mem_univ _,?_⟩
    simp [j,show a.val < b.val from hab,hp]

def copies (P : I → Path V) (n : ℕ) (i : I × Fin n) := P i.1

open scoped Fin.NatCast

def mark (w : Side P → ℕ) (d : Corner (copies P n)) : V × Fin n :=
  (color (copies P n) d, d.1.2 + ↑(height (fun j => w ⟨d.1.1,j⟩) d.2))

def lifted (w : Side P → ℕ) := readFaces (copies P n) (mark w)

theorem image (w : Side P → ℕ) (i : I × Fin n) :
    (lifted w i).relabel Prod.fst = P i.1 :=
  read_relabel (copies P n) (mark w) Prod.fst (fun _ => rfl) i

theorem simple (w : Side P → ℕ) (hp : ∀ d, 0 < w d)
    (hb : ∀ i, (∑ j, w ⟨i,j⟩) < n) (i : I × Fin n) : (lifted w i).Simple := by
  rw [Path.Simple,lifted,readFaces,Path.tabulate_nodes,List.nodup_ofFn]
  let v := fun j => w ⟨i.1,j⟩
  have hm := increasing (w := v) (fun j => hp ⟨i.1,j⟩)
  have bound (j : Fin ((P i.1).sides.length+1)) : height v j < n := by
    have hh := hm.monotone (Fin.le_last j)
    rw [last] at hh
    exact lt_of_le_of_lt hh (hb i.1)
  intro a b he
  have hh : i.2 + (height v a : Fin n) = i.2 + (height v b : Fin n) := congrArg Prod.snd he
  have eq := congrArg Fin.val (add_left_cancel hh)
  change height v a % n = height v b % n at eq
  rw [Nat.mod_eq_of_lt (bound a),Nat.mod_eq_of_lt (bound b)] at eq
  exact hm.injective eq

def reindex (w : Side P → ℕ) : Side (copies P n) ≃ Side P × Fin n where
  toFun s := (⟨s.1.1,s.2⟩,s.1.2 + ↑(height (fun j => w ⟨s.1.1,j⟩) s.2.castSucc))
  invFun s := ⟨(s.1.1,s.2 - ↑(height (fun j => w ⟨s.1.1,j⟩) s.1.2.castSucc)),s.1.2⟩
  left_inv := by
    rintro ⟨⟨i,t⟩,j⟩
    exact congrArg (fun u : Fin n => (⟨(i,u),j⟩ : Side (copies P n)))
      (add_sub_cancel_right t (height (fun k => w ⟨i,k⟩) j.castSucc : Fin n))
  right_inv := by
    rintro ⟨⟨i,j⟩,t⟩
    exact Prod.ext rfl (sub_add_cancel t (height (fun k => w ⟨i,k⟩) j.castSucc : Fin n))

def slot (w : Side P → ℕ) : Side (lifted (n := n) w) ≃ Side P × Fin n :=
  (readSides (copies P n) (mark w)).symm.trans (reindex w)

theorem side (w : Side P → ℕ) (d : Side (lifted (n := n) w)) :
    let s := slot w d
    label (lifted w) d =
      (((label P s.1).1,s.2),((label P s.1).2,s.2 + ↑(w s.1))) := by
  obtain ⟨s,rfl⟩ := (readSides (copies P n) (mark w)).surjective d
  dsimp only
  have hs : slot w (readSides (copies P n) (mark w) s) = reindex w s :=
    congrArg (reindex w) ((readSides (copies P n) (mark w)).symm_apply_apply s)
  rw [hs]
  refine (read_label (copies P n) (mark w) s).trans ?_
  rw [foot_ordinary (copies P n) s,tip_ordinary (copies P n) s]
  have hj : reindex w s = ((⟨s.1.1,s.2⟩ : Side P),s.1.2 +
      (height (fun j => w ⟨s.1.1,j⟩) s.2.castSucc : Fin n)) := rfl
  rw [hj]
  simp only [mark,color,copies,label,← Path.endpoints,next,Nat.cast_add,add_assoc]

def liftPair (b : Pairing P Q) (w : Side P → ℕ)
    (he : ∀ i, (∑ j, w ⟨i,j⟩) = ∑ j, w (b.matchSide.symm ⟨i,j⟩)) :
    Pairing (lifted (n := n) w) (lifted (n := n) (w ∘ b.matchSide.symm)) where
  start := by
    rintro ⟨i,t⟩
    simp [lifted,readFaces,Path.tabulate_start,mark,color,copies,first,b.start]
  finish := by
    rintro ⟨i,t⟩
    simp [lifted,readFaces,Path.tabulate_finish,mark,color,copies,last,b.finish,he]
  matchSide := (slot w).trans ((Equiv.prodCongr b.matchSide (Equiv.refl _)).trans
    (slot (w ∘ b.matchSide.symm)).symm)
  same := by
    intro d
    rw [side,side]
    simp [b.same]

end UniqueShortestPaths.Sheets
end

/-! In the Lemma 4.3 construction, shadow safety passes to a new
colorful system whose edge projections have unique continuation
from each fixed starting vertex. -/
noncomputable section
namespace UniqueShortestPaths.Shadow
open List
open scoped Classical
variable {I U V W : Type*} {S : I → Path W}
    {T : Set (Path V)} {A : Set (Path U)} {g : U → V} {f : V → W}

def Continuation (A : Set (Path U)) (g : U → V) :=
  ∀ a b c, AdjacentIn A a b → AdjacentIn A a c → g b = g c → b = c

theorem lift_unique (hc : Continuation A g) {l r : List U}
    (hl : l.IsChain (AdjacentIn A)) (hr : r.IsChain (AdjacentIn A))
    (he : l.head? = r.head?) (hm : l.map g = r.map g) : l = r := by
  induction l generalizing r with
  | nil => simpa using hm
  | cons x l ih =>
    cases r with
    | nil => contradiction
    | cons y r =>
      obtain rfl : x = y := Option.some.inj he
      have heq := (cons.inj hm).2
      cases l with
      | nil => simp_all
      | cons a l =>
        cases r with
        | nil => contradiction
        | cons b r =>
          obtain ⟨ha,hl⟩ := isChain_cons_cons.mp hl
          obtain ⟨hb,hr⟩ := isChain_cons_cons.mp hr
          have h := hc x a b ha hb (cons.inj heq).1
          exact congrArg (List.cons x) (ih hl hr (by simp [h]) heq)

theorem through (h : ShadowSafe T S f) (hp : ∀ p ∈ A, p.relabel g ∈ T)
    (hc : Continuation A g) : ShadowSafe A S (f ∘ g) := by
  intro p ha l hx hy hl
  have he : (l.map g).head? = (p.relabel g).nodes.head? := by simp [hx]
  have ht : (l.map g).getLast? = (p.relabel g).nodes.getLast? := by simp [hy]
  have hr : (l.map g).IsChain (AdjacentIn T) := by
    rw [isChain_map]
    refine hl.imp ?_
    rintro a b ⟨q,hq,hab⟩
    exact ⟨q.relabel g,hp q hq,by simpa using hab.map g⟩
  have hr' := h _ (hp p ha) _ he ht hr
  simp only [InShadow,map_map,Path.relabel_nodes] at hr'
  constructor
  · intro hw
    exact lift_unique hc (prescribed ha) hl hx.symm (hr'.mp hw)
  · rintro rfl
    exact hr'.mpr rfl

end UniqueShortestPaths.Shadow
end

/-! The matching switch in Lemma 4.2, used to separate side
occurrences before applying the construction of Lemma 4.3. -/
noncomputable section
namespace UniqueShortestPaths.Orbits
open Equiv Equiv.Perm
open scoped Classical
variable {X Y : Type*} [Finite X] {F : Perm X} {a b : X}

abbrev Classes (F : Perm X) := Quotient (SameCycle.setoid F)
def part (F : Perm X) (x : X) : Classes F := Quotient.mk _ x

omit [Finite X] in
theorem eq {x y : X} : part F x = part F y ↔ F.SameCycle x y := Quotient.eq

omit [Finite X] in
theorem step (F : Perm X) (x : X) : part F (F x) = part F x :=
  eq.mpr (SameCycle.rfl.apply_left)

theorem invariant {R : X → Prop} (h : ∀ x, R x → R (F x))
    (ha : R a) (hab : F.SameCycle a b) : R b := by
  obtain ⟨n,rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction n with
  | zero => exact ha
  | succ n ih => rw [pow_succ',mul_apply]; exact h _ ih

variable [DecidableEq X]

def twist (F : Perm X) (a b : X) := F * swap a b

theorem collect (h : ¬F.SameCycle a b) : (twist F a b).SameCycle a b := by
  by_contra hn
  have ha : (twist F a b).SameCycle a (F b) := by
    simpa [twist] using (SameCycle.rfl (f := twist F a b) (x := a)).apply_right
  have step' (x : X) (hx : F.SameCycle b x ∧ (twist F a b).SameCycle a x) :
      F.SameCycle b (F x) ∧ (twist F a b).SameCycle a (F x) := by
    have hxa : x ≠ a := by rintro rfl; exact h hx.1.symm
    have hxb : x ≠ b := by rintro rfl; exact hn hx.2
    refine ⟨hx.1.apply_right,?_⟩
    simpa only [twist,mul_apply,swap_apply_of_ne_of_ne hxa hxb] using hx.2.apply_right
  exact hn (invariant (F := F) (a := F b) (b := b) step'
    ⟨SameCycle.rfl.apply_right,ha⟩ SameCycle.rfl.apply_left).2

theorem separate (hne : a ≠ b) (h : F.SameCycle a b) :
    ¬ (twist F a b).SameCycle a b := by
  have hex := h.symm.exists_nat_pow_eq
  let n := Nat.find hex
  have hna : (F ^ n) b = a := Nat.find_spec hex
  have hn : 0 < n := Nat.pos_of_ne_zero fun he =>
    hne (by simpa [he] using hna.symm)
  let R := fun x => ∃ j : ℕ, 0 < j ∧ j ≤ n ∧ (F ^ j) b = x
  have ha : R a := ⟨n,hn,le_rfl,hna⟩
  have hb : ¬ R b := by
    rintro ⟨j,hj,hjn,hjb⟩
    have e : (F ^ (n-j)) b = a := by
      calc
        _ = (F ^ (n-j)) ((F^j) b) := by rw [hjb]
        _ = (F ^ (n-j+j)) b := by rw [pow_add,mul_apply]
        _ = a := by rw [Nat.sub_add_cancel hjn,hna]
    exact (Nat.not_le_of_gt (Nat.sub_lt hn hj)) (show n ≤ n-j from Nat.find_min' hex e)
  refine fun h' => hb (invariant ?_ ha h')
  intro x hx
  have hxb : x ≠ b := by rintro rfl; exact hb hx
  by_cases he : x = a
  · exact ⟨1,Nat.zero_lt_one,hn,by simp [he,twist]⟩
  obtain ⟨j,hj,hjn,hx'⟩ := hx
  have hh : j ≠ n := fun eq => he (hx'.symm.trans (eq ▸ hna))
  exact ⟨j+1,by omega,by omega,by rw [pow_succ',mul_apply,hx',twist,mul_apply,
    swap_apply_of_ne_of_ne he hxb]⟩

omit [Finite X] in
theorem rewrite_step (g : X → Y) (hg : ∀ x, g (F x) = g x) (he : g a = g b)
    (x : X) : g (twist F a b x) = g x := by
  rw [twist,mul_apply,hg]
  by_cases h : x = a
  · simp [h,he]
  by_cases j : x = b
  · simp [j,he]
  rw [swap_apply_of_ne_of_ne h j]

def count (F : Perm X) := Nat.card (Classes F)

def redirect (g : Classes F → Y) (he : g (part F a) = g (part F b)) :
    Classes (twist F a b) → Y :=
  Quotient.lift (g ∘ part F) (by
    intro x y h
    exact invariant (R := fun z => g (part F x) = g (part F z))
      (fun z hz => hz.trans (rewrite_step (g ∘ part F) (fun u => congrArg g (step F u)) he z).symm)
      rfl (show (twist F a b).SameCycle x y from h))

theorem increase (hne : a ≠ b) (h : F.SameCycle a b) :
    count F < count (twist F a b) := by
  let G := twist F a b
  let _ := Fintype.ofFinite (Classes F)
  let _ := Fintype.ofFinite (Classes G)
  let g := redirect (F := F) (a := a) (b := b) id (eq.mpr h)
  have onto : Function.Surjective g := by
    intro y
    obtain ⟨x,rfl⟩ := Quotient.exists_rep y
    exact ⟨part G x,rfl⟩
  have ni : ¬ Function.Injective g :=
    fun hi => separate hne h (eq.mp (hi (a₁ := part G a) (a₂ := part G b) (eq.mpr h)))
  rw [count,count,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective g onto ni

theorem bound (F : Perm X) (a b : X) : count F ≤ count (twist F a b) + 1 := by
  let G := twist F a b
  let r : Classes F → Classes F := fun x => if x = part F a then part F b else x
  have hr : r (part F a) = r (part F b) := by simp [r]
  let g := redirect r hr
  let f : Option (Classes G) → Classes F := fun x => x.elim (part F a) g
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := Quotient.exists_rep y
    by_cases hx : part F x = part F a
    · exact ⟨none,hx.symm⟩
    exact ⟨some (part G x),show r (part F x) = part F x from ite_eq_right hx⟩
  let _ := Fintype.ofFinite (Classes F)
  let _ := Fintype.ofFinite (Classes G)
  simpa [count,G,Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective f onto

theorem away (h : F.SameCycle a b) {x y : X} (hx : ¬ F.SameCycle x a)
    (hy : F.SameCycle x y) : (twist F a b).SameCycle x y := by
  have hstep (z : X) (hz : F.SameCycle x z ∧ (twist F a b).SameCycle x z) :
      F.SameCycle x (F z) ∧ (twist F a b).SameCycle x (F z) := by
    have hza : z ≠ a := fun he => hx (he ▸ hz.1)
    have hzb : z ≠ b := fun he => hx ((hz.1.trans (he.sameCycle F)).trans h.symm)
    refine ⟨hz.1.apply_right,?_⟩
    simpa only [twist,mul_apply,swap_apply_of_ne_of_ne hza hzb] using hz.2.apply_right
  exact (invariant hstep ⟨SameCycle.rfl,SameCycle.rfl⟩ hy).2

theorem preserve (h : ¬ F.SameCycle a b) {x y : X} (hy : F.SameCycle x y) :
    (twist F a b).SameCycle x y := by
  let G := twist F a b
  have hg : (twist G a b) = F := by ext; simp [G,twist]
  have he := rewrite_step (part G) (step G) (eq.mpr (collect h))
  rw [hg] at he
  exact eq.mp (invariant (F := F) (R := fun z => part G x = part G z)
    (fun z hz => hz.trans (he z).symm) rfl hy)

end UniqueShortestPaths.Orbits
end

/-! A switch exchanges the gray partners of two ordinary sides
with identical directed labels. In the full corner permutation
this changes exactly two arrows at each end. -/
noncomputable section
namespace UniqueShortestPaths.Pairing
open Orbits Equiv
open scoped Classical
variable {I V : Type*} {P Q : I → Path V} {s t : Side P}

def switch (b : Pairing P Q) (h : label P s = label P t) : Pairing P Q where
  start := b.start
  finish := b.finish
  matchSide := (Equiv.swap s t).trans b.matchSide
  same d := (apply_swap_eq_self h d).symm.trans (b.same _)

def fromC (_b : Pairing P Q) (d : Side P) : AllCorners P Q := .inl (foot P (.inr d))
def toC (b : Pairing P Q) (d : Side P) : AllCorners P Q :=
  .inr (tip Q (.inr (b.matchSide d)))

theorem from_inj (b : Pairing P Q) : Function.Injective b.fromC :=
  fun _ _ e => Sum.inr.inj ((foot P).injective (Sum.inl.inj e))

theorem to_inj (b : Pairing P Q) : Function.Injective b.toC :=
  fun _ _ e => b.matchSide.injective (Sum.inr.inj ((tip Q).injective (Sum.inr.inj e)))

theorem switch_turn (b : Pairing P Q) (h : label P s = label P t) :
    (b.switch h).turn =
      twist (twist b.turn (b.fromC s) (b.fromC t)) (b.toC s) (b.toC t) := by
  ext x
  rw [twist,twist,Perm.mul_apply,Perm.mul_apply]
  cases x with
  | inl x =>
    rw [swap_apply_of_ne_of_ne (a := b.toC s) (b := b.toC t) (x := Sum.inl x) (by simp [toC]) (by simp [toC])]
    obtain ⟨d,rfl⟩ := (foot P).surjective x
    cases d with
    | inl i =>
      have hi (a : Side P) : Sum.inl (foot P (.inl i)) ≠ b.fromC a :=
        fun e => Sum.inl_ne_inr ((foot P).injective (Sum.inl.inj e))
      rw [swap_apply_of_ne_of_ne (hi _) (hi _)]
      simp [turn,outMap,glue,switch]
    | inr d =>
      rw [show Sum.inl (foot P (.inr d)) = b.fromC d from rfl,
        b.from_inj.swap_apply]
      simp [fromC,turn,outMap,glue,switch]
  | inr x =>
    obtain ⟨d,rfl⟩ := (tip Q).surjective x
    cases d with
    | inl i =>
      have hi (a : Side P) : Sum.inr (tip Q (.inl i)) ≠ b.toC a :=
        fun e => Sum.inl_ne_inr ((tip Q).injective (Sum.inr.inj e))
      rw [swap_apply_of_ne_of_ne (hi _) (hi _),
        swap_apply_of_ne_of_ne (by simp [fromC]) (by simp [fromC])]
      simp [turn,inMap,glue,switch]
    | inr d =>
      obtain ⟨e,rfl⟩ := b.matchSide.surjective d
      rw [show Sum.inr (tip Q (.inr (b.matchSide e))) = b.toC e from rfl,
        b.to_inj.swap_apply,swap_apply_of_ne_of_ne (by simp [toC,fromC]) (by simp [toC,fromC])]
      simp [toC,turn,inMap,glue,switch]

def Best (b : Pairing P Q) := ∀ c : Pairing P Q, count c.turn ≤ count b.turn

variable [Finite I]

theorem best (b : Pairing P Q) : ∃ c : Pairing P Q, c.Best := by
  let _ : Finite (Pairing P Q) := Finite.of_injective (fun c => c.matchSide)
    (by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ e; cases e; rfl)
  let _ := Fintype.ofFinite (Pairing P Q)
  obtain ⟨c,_,hc⟩ := Finset.exists_max_image Finset.univ
    (fun c : Pairing P Q => count c.turn) ⟨b,Finset.mem_univ _⟩
  exact ⟨c,fun d => hc d (Finset.mem_univ _)⟩

theorem move {b : Pairing P Q} (hm : b.Best) (h : label P s = label P t)
    (hne : s ≠ t) (hc : b.turn.SameCycle (b.fromC s) (b.fromC t)) :
    (b.switch h).Best ∧
    (b.switch h).turn.SameCycle (b.toC s) (b.toC t) ∧
    ∀ x y, ¬ b.turn.SameCycle x (b.fromC s) → b.turn.SameCycle x y →
      (b.switch h).turn.SameCycle x y := by
  let F := twist b.turn (b.fromC s) (b.fromC t)
  have hinc : count b.turn < count F := increase (b.from_inj.ne hne) hc
  have hmax := hm (b.switch h)
  rw [switch_turn] at hmax
  have hd : ¬ F.SameCycle (b.toC s) (b.toC t) := by
    intro he
    exact (lt_trans hinc (increase (b.to_inj.ne hne) he)).not_ge hmax
  have hbd := bound F (b.toC s) (b.toC t)
  refine ⟨fun d => (hm d).trans ?_,?_⟩
  · rw [switch_turn]
    exact Nat.le_of_lt_succ (lt_of_lt_of_le hinc hbd)
  rw [switch_turn]
  exact ⟨collect hd,fun _ _ hx hy => preserve hd (away hc hx hy)⟩

end UniqueShortestPaths.Pairing
end

/-! At a maximum, two lifts of the same simple path with the
same endpoints use the same sequence of ordinary side positions. -/
noncomputable section
namespace UniqueShortestPaths.Pairing
open Orbits
open scoped Classical
variable {I V : Type*} {P Q : I → Path V} {s t : Side P}

def stopC (_b : Pairing P Q) (d : Side P) : AllCorners P Q := .inl (tip P (.inr d))

theorem endsC (b : Pairing P Q) (d : Side P) :
    (paint P Q (b.fromC d),paint P Q (b.stopC d)) = label P d := by
  simp only [paint,fromC,stopC,Sum.elim_inl,color,foot_ordinary,tip_ordinary]
  exact Path.endpoints _ _

theorem atEnd (b : Pairing P Q) (d : Side P) :
    b.vertex (b.stopC d) = b.vertex (b.toC d) := (b.endpoint_gluing (.inr d)).2

def Travel (b : Pairing P Q) (x y : AllCorners P Q) : List (Side P) → Prop
  | [] => b.vertex x = b.vertex y
  | d :: ds => b.vertex x = b.vertex (b.fromC d) ∧ b.Travel (b.stopC d) y ds

def trail (P : I → Path V) (Q : I → Path V) (y : AllCorners P Q) (l : List (Side P)) :=
  l.map (fun d => (label P d).1) ++ [paint P Q y]

variable {b : Pairing P Q} {x y z : AllCorners P Q} {l r : List (Side P)}

theorem Travel.start (h : b.Travel x y l) (h' : b.Travel z y l) :
    b.vertex x = b.vertex z := by
  cases l with
  | nil => rw [Travel] at h h'; exact h.trans h'.symm
  | cons => rw [Travel] at h h'; exact h.1.trans h'.1.symm

theorem Travel.keep (h : b.Travel x y l) (c : Pairing P Q) (v : V)
    (hv : v ∉ trail P Q y l)
    (hp : ∀ u w, paint P Q w ≠ v → b.vertex u = b.vertex w → c.vertex u = c.vertex w) :
    c.Travel x y l := by
  induction l generalizing x with
  | nil =>
    rw [Travel] at h ⊢
    exact hp x y (fun he => hv (by simp [trail,he])) h
  | cons d ds ih =>
    rw [Travel] at h ⊢
    change v ∉ (label P d).1 :: trail P Q y ds at hv
    simp only [List.mem_cons,not_or] at hv
    exact ⟨hp _ (b.fromC d) (by rw [← b.endsC d] at hv; exact Ne.symm hv.1) h.1,
      ih h.2 hv.2⟩

variable [Finite I]

theorem change_side (hm : b.Best) (he : label P s = label P t)
    (hne : s ≠ t) (hc : b.vertex (b.fromC s) = b.vertex (b.fromC t))
    (hxy : (label P s).1 ≠ (label P s).2) :
    ∃ c : Pairing P Q, c.Best ∧ c.vertex (b.stopC s) = c.vertex (b.stopC t) ∧
      b.vertex (b.stopC s) ≠ b.vertex (b.stopC t) ∧
      ∀ u w, paint P Q w ≠ (label P s).1 → b.vertex u = b.vertex w →
        c.vertex u = c.vertex w := by
  have hsc := (b.link _ _).mp hc
  obtain ⟨hm',hmerge,hkeep⟩ := move hm he hne hsc
  let c := b.switch he
  have keep (u w) (hw : paint P Q w ≠ (label P s).1) (h : b.vertex u = b.vertex w) :
      c.vertex u = c.vertex w := by
    symm
    apply (c.link _ _).mpr
    refine hkeep w u ?_ ((b.link _ _).mp h.symm)
    intro h'
    apply hw
    rw [← b.endsC s]
    exact congrArg b.project ((b.link _ _).mpr h')
  refine ⟨c,hm',?_,?_,keep⟩
  · have hleft : c.vertex (b.stopC s) = c.vertex (b.toC t) := by
      simpa [c,stopC,toC,switch] using c.atEnd s
    have hright : c.vertex (b.stopC t) = c.vertex (b.toC s) := by
      simpa [c,stopC,toC,switch] using c.atEnd t
    exact hleft.trans (((c.link _ _).mpr hmerge).symm.trans hright.symm)
  intro h
  have h' : b.vertex (b.toC s) = b.vertex (b.toC t) :=
    (b.atEnd s).symm.trans (h.trans (b.atEnd t))
  have hx : ¬ b.turn.SameCycle (b.toC s) (b.fromC s) := by
    intro e
    apply hxy
    rw [← b.endsC s]
    exact congrArg b.project (((b.link _ _).mpr e).symm.trans (b.atEnd s).symm)
  have hi := increase (b.from_inj.ne hne) hsc
  have hj := increase (b.to_inj.ne hne) (away hsc hx ((b.link _ _).mp h'))
  have hm0 := hm (b.switch he)
  rw [switch_turn] at hm0
  exact (lt_trans hi hj).not_ge hm0

theorem Travel.marked (h : b.Travel x y l) : paint P Q x ∈ trail P Q y l := by
  cases l with
  | nil =>
    rw [Travel] at h
    exact List.mem_singleton.mpr (congrArg b.project h)
  | cons d ds =>
    rw [Travel] at h
    have he : paint P Q x = paint P Q (b.fromC d) := congrArg b.project h.1
    rw [he]
    exact List.mem_cons.mpr (.inl (congrArg Prod.fst (b.endsC d)))

theorem trace_unique (hm : b.Best) (hu : b.Travel x y l) (hv : b.Travel z y r)
    (he : l.map (label P) = r.map (label P))
    (hs : (trail P Q y l).Nodup) (h : b.vertex x = b.vertex z) : l = r := by
  induction l generalizing b x z r with
  | nil => simpa using he
  | cons d ds ih =>
    cases r with
    | nil => contradiction
    | cons e es =>
      obtain ⟨hde,ht⟩ := List.cons.inj he
      rw [Travel] at hu hv
      change ((label P d).1 :: trail P Q y ds).Nodup at hs
      obtain ⟨hn,hs⟩ := List.nodup_cons.mp hs
      by_cases h' : d = e
      · subst e
        exact congrArg (List.cons d) (ih hm hu.2 hv.2 ht hs rfl)
      have hx : (label P d).1 ≠ (label P d).2 := by
        intro eq
        apply hn
        rw [eq,← b.endsC d]
        exact hu.2.marked
      have hstart := hu.1.symm.trans (h.trans hv.1)
      obtain ⟨c,hc,hnew,hold,hkeep⟩ := change_side hm hde h' hstart hx
      have htr : trail P Q y ds = trail P Q y es := by
        simpa [trail,Function.comp_def] using
          congrArg (fun l => l.map Prod.fst ++ [paint P Q y]) ht
      have ht' := ih hc (hu.2.keep c _ hn hkeep)
        (hv.2.keep c _ (htr ▸ hn) hkeep) ht hs hnew
      subst es
      exact (hold (hu.2.start hv.2)).elim

end UniqueShortestPaths.Pairing
end

/-! Consequences of vertex maximization. Distinct side positions
cannot be parallel. Lifts of a simple label sequence with both
endpoints prescribed are unique. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
variable {I V J W : Type*} {P Q : I → Path V}

theorem side_position {a b : V} (h : AdjacentIn (Set.range P) a b) :
    ∃ d : Side P, label P d = (a,b) := by
  obtain ⟨_,⟨i,rfl⟩,l,r,he⟩ := h
  suffices ∀ p : Path V, p.nodes = l ++ a :: b :: r → (a,b) ∈ p.sides by
    obtain ⟨j,hj,hj'⟩ := List.getElem_of_mem (this (P i) (by simp [← he]))
    exact ⟨⟨i,⟨j,hj⟩⟩,hj'⟩
  clear he
  intro p
  induction p generalizing l with
  | last x =>
    intro e
    have := congrArg List.length e
    simp [Path.nodes] at this
    omega
  | step x p ih =>
    intro e
    cases l with
    | nil =>
      obtain ⟨rfl,hp⟩ := List.cons.inj e
      have hb : p.source = b := by
        have eq := (Shadow.ends p).1
        rw [hp] at eq
        exact Option.some.inj eq.symm
      simp [Path.sides,hb]
    | cons y l => exact List.mem_cons_of_mem _ (ih _ (List.cons.inj e).2)

namespace Pairing
variable [Finite I] {b : Pairing P Q} {x y : AllCorners P Q}

theorem steps (b : Pairing P Q) (p : Path b.Vertex)
    (h : p.nodes.IsChain (AdjacentIn (Set.range (readFaces P b.left))))
    (hx : b.vertex x = p.source) (hy : b.vertex y = p.target) :
    ∃ l, b.Travel x y l ∧ l.map (label P) = (p.relabel b.project).sides ∧
      p.nodes = l.map (b.vertex ∘ b.fromC) ++ [b.vertex y] ∧
      trail P Q y l = (p.relabel b.project).nodes := by
  induction p generalizing x with
  | last a =>
    exact ⟨[],hx.trans hy.symm,rfl,by simp [Path.nodes,hy,Path.target],
      by simp [trail,Path.relabel,Path.nodes,← show b.vertex y = a from hy]; rfl⟩
  | step a p ih =>
    have h' : p.nodes = p.source :: p.nodes.tail := by cases p <;> rfl
    rw [Path.nodes,h',List.isChain_cons_cons] at h
    obtain ⟨d,hd⟩ := side_position h.1
    obtain ⟨s,rfl⟩ := (readSides P b.left).surjective d
    rw [read_label] at hd
    have h₁ : b.vertex (b.fromC s) = a := (Prod.mk.inj hd).1
    have h₂ : b.vertex (b.stopC s) = p.source := (Prod.mk.inj hd).2
    obtain ⟨l,hl,hl',he,ht⟩ := ih (x := b.stopC s) (by rw [h']; exact h.2) h₂ hy
    have hlab : label P s = (b.project a,b.project p.source) := by
      rw [← b.endsC s,← h₁,← h₂]
      rfl
    refine ⟨s :: l,⟨hx.trans h₁.symm,hl⟩,?_,?_,?_⟩
    · simp [Path.relabel,Path.sides,hlab,hl']
    · simp [Path.nodes,he,h₁]
    change (label P s).1 :: trail P Q y l = _
    rw [ht,hlab]; rfl

theorem unique_walk (hm : b.Best) {p q : Path b.Vertex}
    (hp : p.nodes.IsChain (AdjacentIn (Set.range (readFaces P b.left))))
    (hq : q.nodes.IsChain (AdjacentIn (Set.range (readFaces P b.left))))
    (h₁ : p.source = q.source) (h₂ : p.target = q.target)
    (he : p.relabel b.project = q.relabel b.project)
    (hs : (p.relabel b.project).Simple) : p = q := by
  obtain ⟨x,hx⟩ : ∃ x, b.vertex x = p.source := Quotient.exists_rep _
  obtain ⟨y,hy⟩ : ∃ y, b.vertex y = p.target := Quotient.exists_rep _
  obtain ⟨l,hl,hpl,hep,he'⟩ := b.steps p hp hx hy
  obtain ⟨r,hr,hqr,heq,_⟩ := b.steps q hq (hx.trans h₁) (hy.trans h₂)
  rw [he] at hpl
  have eq := trace_unique hm hl hr (hpl.trans hqr.symm) (by rw [he']; exact hs) rfl
  exact Path.nodes_inj (by rw [hep,heq,eq])

theorem safe_lift (hm : b.Best) (hs : ∀ i, (P i).Simple) {S : J → Path W} {f : V → W}
    (h : ShadowSafe (Set.range P) S f) :
    ShadowSafe (Set.range (readFaces P b.left)) S (f ∘ b.project) := by
  rintro _ ⟨i,rfl⟩ l hx hy hl
  let p := readFaces P b.left i
  have hi : ∀ q ∈ Set.range (readFaces P b.left), q.relabel b.project ∈ Set.range P := by
    rintro _ ⟨j,rfl⟩; exact ⟨j,(b.left_image j).symm⟩
  have he : (l.map b.project).head? = (P i).nodes.head? := by
    rw [← b.left_image i,Path.relabel_nodes,List.head?_map,List.head?_map,hx]
  have ht : (l.map b.project).getLast? = (P i).nodes.getLast? := by
    rw [← b.left_image i,Path.relabel_nodes,List.getLast?_map,List.getLast?_map,hy]
  have hr : (l.map b.project).IsChain (AdjacentIn (Set.range P)) := by
    rw [List.isChain_map]
    refine hl.imp ?_
    rintro a d ⟨q,hq,had⟩
    exact ⟨q.relabel b.project,hi q hq,by simpa using had.map b.project⟩
  have h' := h _ (Set.mem_range_self i) _ he ht hr
  simp only [InShadow,List.map_map] at h'
  constructor
  · intro hw
    have hn : l ≠ [] := by intro e; simp [e,(Shadow.ends _).1] at hx
    obtain ⟨q,rfl⟩ := Shadow.asPath hn
    rw [(Shadow.ends _).1,(Shadow.ends _).1] at hx
    rw [(Shadow.ends _).2,(Shadow.ends _).2] at hy
    have eq : p.relabel b.project = q.relabel b.project := by
      rw [show p.relabel b.project = P i from b.left_image i]
      exact Path.nodes_inj (by rw [Path.relabel_nodes]; exact h'.mp hw)
    exact congrArg Path.nodes (unique_walk hm (Shadow.prescribed (Set.mem_range_self i)) hl
      (Option.some.inj hx.symm) (Option.some.inj hy.symm) eq (by rw [b.left_image]; exact hs i))
  · rintro rfl
    exact h'.mpr (by rw [← Path.relabel_nodes,b.left_image])

theorem distinct_sides (hm : b.Best) (hs : ∀ i, (P i).Simple) :
    Function.Injective (label (readFaces P b.left)) := by
  intro d e he
  obtain ⟨s,rfl⟩ := (readSides P b.left).surjective d
  obtain ⟨t,rfl⟩ := (readSides P b.left).surjective e
  rw [read_label,read_label] at he
  have h₁ : b.vertex (b.fromC s) = b.vertex (b.fromC t) := (Prod.mk.inj he).1
  have h₂ : b.vertex (b.stopC s) = b.vertex (b.stopC t) := (Prod.mk.inj he).2
  have hl : label P s = label P t := by
    rw [← b.endsC s,← b.endsC t]
    exact Prod.ext (congrArg b.project h₁) (congrArg b.project h₂)
  have hn : (label P s).1 ≠ (label P s).2 :=
    Path.proper_side (Path.simple_proper (hs s.1)) _ (List.get_mem _ _)
  apply congrArg
  by_contra h
  obtain ⟨_,_,_,hd,_⟩ := change_side hm hl h h₁ hn
  exact hd h₂

end Pairing
end UniqueShortestPaths
end

/-! An ordered subsequence of a prescribed path using only
prescribed edges is contiguous in a simple consistent system. -/
noncomputable section
namespace UniqueShortestPaths.Shadow
open List
open scoped Classical
variable {V I J : Type*} {S : J → Path V} {i : J} {l r : List V}

theorem no_gap (hs : ∀ i, (S i).Simple) (hc : Consistent S)
    (he : l.IsChain (AdjacentIn (Set.range S))) (ht : l <+ r)
    (hr : r <:+: (S i).nodes) : l <:+: r := by
  induction l generalizing r with
  | nil => exact ⟨[],r,by simp⟩
  | cons a l ih =>
    obtain ⟨m,n,rfl,ha,hsub⟩ := cons_sublist_iff.mp ht
    obtain ⟨u,v,rfl⟩ := append_of_mem ha
    cases l with
    | nil => exact ⟨u,v ++ n,by simp⟩
    | cons b l =>
      obtain ⟨⟨_,⟨j,rfl⟩,hab⟩,hchain⟩ := isChain_cons_cons.mp he
      obtain ⟨x,y,hxy⟩ := ih hchain hsub ((show n <:+: (u ++ a :: v) ++ n from
        ⟨u ++ a :: v,[],by simp⟩).trans hr)
      subst n
      have hseg : (a :: (v ++ x) ++ [b]) <:+: (S i).nodes := by
        exact IsInfix.trans ⟨u,l ++ y,by simp⟩ hr
      have eq := interval hs hc hseg hab (by simp) (by rw [getLast?_append]; rfl) (by simp)
      have hnil : v = [] ∧ x = [] := by
        have hlen := congrArg List.length eq
        simp at hlen
        exact ⟨length_eq_zero_iff.mp (by omega),length_eq_zero_iff.mp (by omega)⟩
      exact ⟨u,y,by simp [hnil.1,hnil.2]⟩

theorem identity_safe (hs : ∀ i, (S i).Simple) (hc : Consistent S) :
    ShadowSafe (Set.range S) S id := by
  rintro _ ⟨i,rfl⟩ q hx hy hw
  constructor
  · rintro ⟨j,hj⟩
    rw [List.map_id] at hj
    exact interval hs hc (infix_refl _) (no_gap hs hc hw hj (infix_refl _))
      hx.symm hy.symm (S i).nodes_ne_nil
  rintro rfl
  exact ⟨i,by simp⟩

theorem simple {U : Type*} {P : I → Path U} {f : U → V}
    (hs : ∀ i, (S i).Simple) (h : ShadowSafe (Set.range P) S f) (i : I) :
    (P i).Simple := by
  obtain ⟨j,hj⟩ := mapped h (Set.mem_range_self i)
  exact (hj.nodup (hs j)).of_map _

theorem consistent {U : Type*} {P : I → Path U} {f : U → V}
    (hs : ∀ i, (S i).Simple) (hc : Consistent S) (h : ShadowSafe (Set.range P) S f) :
    Consistent P := by
  intro i j p q hp hq he ht _
  apply Path.nodes_inj
  exact segment hs hc h (Set.mem_range_self i) hp p.nodes_ne_nil
    (by rw [(ends q).1,(ends p).1,he]) (by rw [(ends q).2,(ends p).2,ht])
    ((prescribed (Set.mem_range_self j)).infix hq)
    (shrink (mapped h (Set.mem_range_self j)) hq.sublist)

end UniqueShortestPaths.Shadow
end

/-! Preserve nonparallelism and lift shadow safety through the
three operations on faces: restriction, sheets, and sewing. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
variable {I J U V W : Type*} {P Q : I → Path U} {S : J → Path V}

theorem lemma_4_2 [Finite I] {P Q : I → Path V} {b : Pairing P Q}
    (hm : b.Best) (hs : ∀ j, (S j).Simple) (hc : Consistent S)
    (h : Set.range P ⊆ Set.range S) :
    Function.Injective (label (readFaces P b.left)) ∧
    ShadowSafe (Set.range (readFaces P b.left)) S b.project := by
  have hr := lemma_4_4 hs hc (Shadow.identity_safe hs hc) (Subsystem.refl.subset h)
  have hp := Shadow.simple hs hr
  exact ⟨Pairing.distinct_sides hm hp,Pairing.safe_lift hm hp hr⟩

namespace Simplify
def single (P : I → Path U) (f : U → V) :=
  Function.Injective fun d : Side P => ((label P d).1,f (label P d).2)

theorem inherits {f : U → V} (h : single P f) :
    Function.Injective (label P) ∧ Shadow.Continuation (Set.range P) f := by
  constructor
  · intro a b e
    apply h
    simp only [e]
  intro a b c hab hac he
  obtain ⟨d,hd⟩ := side_position hab
  obtain ⟨e,he'⟩ := side_position hac
  have hh : d = e := h (by simp only [hd,he',he])
  exact (Prod.mk.inj (hd.symm.trans (by rw [hh,he']))).2

theorem select (h : Function.Injective (label P)) (k : J ↪ I) :
    Function.Injective (label (P ∘ k)) := by
  rintro ⟨i,d⟩ ⟨j,e⟩ he
  have hh := h (a₁ := ⟨k i,d⟩) (a₂ := ⟨k j,e⟩) he
  have eq : i = j := k.injective (congrArg Sigma.fst hh)
  subst j
  exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj hh).2)

theorem sheets {n : ℕ} [NeZero n] (h : Function.Injective (label P)) (w : Side P → ℕ) :
    single (Sheets.lifted (n := n) w) Prod.fst := by
  intro d e he
  simp only [Sheets.side,Prod.mk.injEq] at he
  exact (Sheets.slot w).injective (Prod.ext (h (Prod.ext he.1.1 he.2)) he.1.2)

theorem sewn [Finite I] (h : Function.Injective (label P)) (b : Pairing P Q) :
    single (readFaces P b.left) b.project := by
  intro d e he
  obtain ⟨s,rfl⟩ := (readSides P b.left).surjective d
  obtain ⟨t,rfl⟩ := (readSides P b.left).surjective e
  simp only [read_label,Prod.mk.injEq] at he
  apply congrArg
  apply h
  rw [← b.endsC s,← b.endsC t]
  exact Prod.ext (congrArg b.project he.1) he.2

end Simplify
end UniqueShortestPaths
end

/-! Check the input to the minimal support construction and
the projected gray words, including the short-word cases. -/
noncomputable section
namespace UniqueShortestPaths.Simplify
open scoped Classical
variable {I J U V W : Type*} {P Q : I → Path U} {S : J → Path V} {π : U → V}

theorem compose (p : Path U) (g : U → V) (f : V → W) :
    p.relabel (f ∘ g) = (p.relabel g).relabel f := Path.nodes_inj (by simp)

theorem simple_of {p : Path U} {q : Path V} (h : p.relabel π = q)
    (hs : q.Simple) : p.Simple :=
  List.Nodup.of_map π (by rw [← Path.relabel_nodes,h]; exact hs)

theorem length_of {p : Path U} {q : Path V} (h : p.relabel π = q) :
    p.nodes.length = q.nodes.length := by rw [← h,Path.relabel_nodes,List.length_map]

theorem valid [Fintype I] (b : Pairing P Q) (hs : ∀ i, ((P i).relabel π).Simple)
    (hd : ∀ i, (Q i).relabel π ≠ (P i).relabel π) : admissible π P Q := by
  refine ⟨fun i => ⟨(b.start i).symm,(b.finish i).symm,?_,fun e => hd i (by rw [e])⟩,?_,hd⟩
  · have hw (j : I) : ((P j).relabel id).Walk (used P) := by
      rw [Path.relabel_id]
      exact ⟨Path.simple_proper (simple_of rfl (hs j)),fun _ h => ⟨j,h⟩⟩
    simpa using (b.transfer id hw i).1
  intro e
  rw [value,value]
  apply le_of_eq
  apply congrArg
  exact Fintype.card_congr (b.swap.matchSide.subtypeEquiv
    (p := fun d => label Q d = e.val) (q := fun d => label P d = e.val)
    (fun d => by rw [b.swap.same d]))

theorem gray (b : Pairing P Q) (hs : ∀ j, (S j).Simple) (hc : Consistent S)
    (h : imagePaths P π ⊆ Set.range S)
    (hd : ∀ i, (Q i).relabel π ≠ (P i).relabel π) (i : I) :
    3 ≤ (Q i).nodes.length ∧ (Q i).relabel π ∉ Set.range S := by
  have hw (j : I) : ((P j).relabel π).Walk (used S) := by
    obtain ⟨k,hk⟩ := h (Set.mem_range_self j)
    change S k = (P j).relabel π at hk
    rw [← hk]
    exact ⟨Path.simple_proper (hs k),fun _ he => ⟨k,he⟩⟩
  obtain ⟨k,hk⟩ := h (Set.mem_range_self i)
  change S k = (P i).relabel π at hk
  have he : ¬ (3 ≤ ((Q i).relabel π).nodes.length → (Q i).relabel π ∈ Set.range S) := by
    intro ha
    apply hd i
    exact (hc.agree hs k _ (b.transfer π hw i) (by simp [hk,b.start])
      (by simp [hk,b.finish]) ha).trans hk
  push Not at he
  simpa using he

end UniqueShortestPaths.Simplify
end

/-! Take a single connected component of the sheet construction.
The projection to the initial colorful system is explicit. -/
noncomputable section
namespace UniqueShortestPaths.Simplify
open scoped Classical
universe u v
variable {I : Type u} {U : Type v} {J V W : Type*}
    {P Q : I → Path U} {S : J → Path V} {T : Set (Path W)} {f : W → V}

/-- Properties of the pair on the actual vertex quotient. -/
structure Result (T : Set (Path W)) (S : J → Path V) (f : W → V)
    (g : Gluing U) (ρ : g.Vertices → W) : Prop where
  color : ∀ i, (g.colorful i).Simple ∧ 3 ≤ (g.colorful i).nodes.length
  gray : ∀ i, (g.gray i).Simple ∧ 3 ≤ (g.gray i).nodes.length
  over : imagePaths g.colorful ρ ⊆ T
  into : imagePaths g.colorful (f ∘ ρ) ⊆ Set.range S
  outside : ∀ i, (g.gray i).relabel (f ∘ ρ) ∉ Set.range S
  unique : Function.Injective (label g.colorful)
  safe : ShadowSafe T S f → ShadowSafe (Set.range g.colorful) S (f ∘ ρ)

theorem Result.pair {g : Gluing U} {ρ : g.Vertices → W} (h : Result T S f g ρ) :
    Set.range g.colorful ≠ Set.range g.gray ∧
      imagePaths g.colorful (f ∘ ρ) ≠ imagePaths g.gray (f ∘ ρ) := by
  suffices hne : imagePaths g.colorful (f ∘ ρ) ≠ imagePaths g.gray (f ∘ ρ) from
    ⟨g.different _ hne,hne⟩
  intro he
  obtain ⟨i⟩ := g.inhabited
  have hin := h.into
  rw [he] at hin
  exact h.outside i (hin (Set.mem_range_self i))

theorem finish [Fintype I] [Nonempty I] (b : Pairing P Q) (ρ : U → W)
    (hs : ∀ j, (S j).Simple) (hc : Consistent S)
    (ht : imagePaths P ρ ⊆ T) (hi : imagePaths P (f ∘ ρ) ⊆ Set.range S)
    (hd : ∀ i, (Q i).relabel (f ∘ ρ) ≠ (P i).relabel (f ∘ ρ))
    (hp : ∀ i, (P i).Simple) (hl : ∀ i, 3 ≤ (P i).nodes.length)
    (hq : ∀ i, (Q i).Simple) (hu : Function.Injective (label P))
    (ha : ShadowSafe T S f → ShadowSafe (Set.range P) S (f ∘ ρ)) :
    ∃ (g : Gluing.{u,v} U) (ψ : g.Vertices → W), Result T S f g ψ := by
  obtain ⟨B,hB,hne,hconn⟩ := b.component
  let g : Gluing.{u,v} U := ⟨B,inferInstance,hne.to_subtype,
    fun i => P i.val,fun i => Q i.val,b.restrict B hB,hconn⟩
  let ψ := ρ ∘ g.pairing.project
  have hlu : Function.Injective (label g.P) :=
    select hu (⟨Subtype.val,Subtype.val_injective⟩ : B ↪ I)
  obtain ⟨hinj,hcont⟩ := inherits (sewn hlu g.pairing)
  have left (i : g.Faces) : (g.colorful i).relabel g.pairing.project = P i.val :=
    g.pairing.left_image i
  have right (i : g.Faces) : (g.gray i).relabel g.pairing.project = Q i.val :=
    g.pairing.right_image i
  refine ⟨g,ψ,fun i => ⟨simple_of (left i) (hp i.val),by rw [length_of (left i)]; exact hl i.val⟩,
    fun i => ⟨simple_of (right i) (hq i.val),by rw [length_of (right i)]; exact (gray b hs hc hi hd i.val).1⟩,
    ?_,?_,?_,hinj,?_⟩
  · rintro _ ⟨i,rfl⟩
    change (g.colorful i).relabel (ρ ∘ g.pairing.project) ∈ T
    rw [compose,left]
    exact ht (Set.mem_range_self i.val)
  · rintro _ ⟨i,rfl⟩
    change (g.colorful i).relabel ((f ∘ ρ) ∘ g.pairing.project) ∈ Set.range S
    rw [compose,left]
    exact hi (Set.mem_range_self i.val)
  · intro i
    change (g.gray i).relabel ((f ∘ ρ) ∘ g.pairing.project) ∉ Set.range S
    rw [compose,right]
    exact (gray b hs hc hi hd i.val).2
  · intro ht'
    exact Shadow.through (g := g.pairing.project) (f := f ∘ ρ) (ha ht') (by rintro _ ⟨i,rfl⟩; exact ⟨i.val,(left i).symm⟩) hcont

end UniqueShortestPaths.Simplify
end

/-! Assemble the replacement pair of Lemma 4.3. The construction
may select and duplicate colorful faces and reroute gray words. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
universe u v
variable {I : Type u} {U : Type v} {J V W : Type*}
    {P Q : I → Path U} {S : J → Path V} {T : Set (Path W)} {f : W → V}

namespace Simplify
open Finset
variable [Fintype I] [Nonempty I]

theorem upstairs (b : Pairing P Q) (ρ : U → W)
    (hs : ∀ j, (S j).Simple) (hc : Consistent S)
    (ht : imagePaths P ρ ⊆ T) (hi : imagePaths P (f ∘ ρ) ⊆ Set.range S)
    (hd : ∀ i, (Q i).relabel (f ∘ ρ) ≠ (P i).relabel (f ∘ ρ))
    (hl : ∀ i, 3 ≤ (P i).nodes.length) (hu : Function.Injective (label P))
    (ha : ShadowSafe T S f → ShadowSafe (Set.range P) S (f ∘ ρ))
    (hir : Transport.Irreducible (fun d : Side P => d.1) (fun d => (b.matchSide d).1)) :
    ∃ (n : ℕ) (g : Gluing.{u,v} (U × Fin n)) (ψ : g.Vertices → W), Result T S f g ψ := by
  obtain ⟨w,hp,he⟩ := b.heights hir
  let n := (∑ i, ∑ j, w ⟨i,j⟩) + 1
  let : NeZero n := ⟨Nat.succ_ne_zero _⟩
  have hb (i : I) : (∑ j, w ⟨i,j⟩) < n :=
    Nat.lt_succ_of_le (single_le_sum (f := fun i => ∑ j, w ⟨i,j⟩)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  let t := w ∘ b.matchSide.symm
  have ht' (i : I) : (∑ j, t ⟨i,j⟩) < n := by rw [← show (∑ j, w ⟨i,j⟩) = ∑ j, t ⟨i,j⟩ from he i]; exact hb i
  obtain ⟨hinj,hcont⟩ := inherits (sheets (n := n) hu w)
  refine ⟨n,finish (Sheets.liftPair (n := n) b w he) (ρ ∘ Prod.fst) hs hc ?_ ?_ ?_
    (Sheets.simple w hp hb) ?_ (Sheets.simple t (fun _ => hp _) ht') hinj ?_⟩
  · rintro _ ⟨i,rfl⟩
    change (Sheets.lifted w i).relabel (ρ ∘ Prod.fst) ∈ T
    rw [compose,Sheets.image]
    exact ht (Set.mem_range_self i.1)
  · rintro _ ⟨i,rfl⟩
    change (Sheets.lifted w i).relabel ((f ∘ ρ) ∘ Prod.fst) ∈ Set.range S
    rw [compose,Sheets.image]
    exact hi (Set.mem_range_self i.1)
  · intro i
    change (Sheets.lifted t i).relabel ((f ∘ ρ) ∘ Prod.fst) ≠
      (Sheets.lifted w i).relabel ((f ∘ ρ) ∘ Prod.fst)
    rw [compose _ Prod.fst,compose _ Prod.fst,Sheets.image,Sheets.image]
    exact hd i.1
  · intro i
    rw [length_of (Sheets.image w i)]
    exact hl i.1
  · intro h
    exact Shadow.through (g := Prod.fst) (f := f ∘ ρ) (ha h) (by rintro _ ⟨i,rfl⟩; exact ⟨i.1,(Sheets.image w i).symm⟩) hcont

end Simplify
open Simplify
variable [Fintype I] [Nonempty I]

/-- Statement-preserving target of the approved alternative construction:
the new colorful system maps down to old colorful words. No claim that
the original gray matchings or the face counts are retained. -/
theorem simple_replacement (b : Pairing P Q) (φ : U → V)
    (hs : ∀ j, (S j).Simple) (hc : Consistent S)
    (hi : imagePaths P φ ⊆ Set.range S)
    (hd : ∀ i, (Q i).relabel φ ≠ (P i).relabel φ)
    (hl : ∀ i, 3 ≤ (P i).nodes.length) :
    ∃ (c : Pairing P Q) (n : ℕ) (g : Gluing.{u,u} (c.Vertex × Fin n))
      (ψ : g.Vertices → U), Result (Set.range P) S φ g ψ := by
  obtain ⟨c,hm⟩ := b.best
  let := Fintype.ofFinite c.Vertex
  let A := readFaces P c.left
  let B := readFaces Q c.right
  have hp (i : I) : ((P i).relabel φ).Simple := by
    obtain ⟨j,hj⟩ := hi (Set.mem_range_self i)
    change S j = (P i).relabel φ at hj
    rw [← hj]; exact hs j
  have hA (i : I) : ((A i).relabel (φ ∘ c.project)).Simple := by
    rw [compose,show (A i).relabel c.project = P i from c.left_image i]
    exact hp i
  have hB (i : I) : (B i).relabel (φ ∘ c.project) ≠ (A i).relabel (φ ∘ c.project) := by
    rw [compose,compose,show (A i).relabel c.project = P i from c.left_image i,
      show (B i).relabel c.project = Q i from c.right_image i]
    exact hd i
  obtain ⟨K,_,_,k,R,d,hr,hir⟩ := core hA (valid c.lifted hA hB)
  have hP (i : I) := simple_of (π := φ) (p := P i) rfl (hp i)
  have ht : imagePaths (A ∘ k) c.project ⊆ Set.range P := by
    rintro _ ⟨i,rfl⟩
    exact ⟨k i,(c.left_image _).symm⟩
  have hi' : imagePaths (A ∘ k) (φ ∘ c.project) ⊆ Set.range S := by
    rintro _ ⟨i,rfl⟩
    change (readFaces P c.left (k i)).relabel (φ ∘ c.project) ∈ Set.range S
    rw [compose,c.left_image]
    exact hi (Set.mem_range_self (k i))
  have hl' (i : K) : 3 ≤ ((A ∘ k) i).nodes.length := by
    change 3 ≤ (readFaces P c.left (k i)).nodes.length
    rw [length_of (c.left_image _)]
    exact hl _
  have sub : Set.range (A ∘ k) ⊆ Set.range A := by
    rintro _ ⟨i,rfl⟩; exact ⟨k i,rfl⟩
  exact ⟨c,upstairs d c.project hs hc ht hi' hr.2.2 hl'
    (select (Pairing.distinct_sides hm hP) k)
    (fun h => lemma_4_4 hs hc (Pairing.safe_lift hm hP h) (Subsystem.refl.subset sub)) hir⟩

end UniqueShortestPaths
end

/-! Apply the construction to the comparison certificate for a
simple consistent input with trivial paths removed. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
universe u v
variable {I : Type u} {V : Type v} [Fintype V] [Fintype I] {S : I → Path V}

theorem simple_obstruction (hs : ∀ j, (S j).Simple) (hc : Consistent S)
    (hl : ∀ j, 3 ≤ (S j).nodes.length) (hn : ¬ Strong S) :
    ∃ (U : Type (max u v)) (g : Gluing.{max u v,max u v} U) (φ : g.Vertices → V),
      Set.range g.colorful ≠ Set.range g.gray ∧
      imagePaths g.colorful φ ⊆ Set.range S ∧ (∀ i, (g.gray i).relabel φ ∉ Set.range S) ∧
      (∀ i, (g.colorful i).Simple ∧ 3 ≤ (g.colorful i).nodes.length) ∧
      (∀ i, (g.gray i).Simple ∧ 3 ≤ (g.gray i).nodes.length) ∧
      Function.Injective (label g.colorful) ∧ ShadowSafe (Set.range g.colorful) S φ := by
  obtain ⟨a,hp,hq⟩ := sew_witness hs hc hn
  obtain ⟨b,hm⟩ := a.pairing.best
  have safe := (lemma_4_2 hm hs hc hp).2
  have hi : imagePaths (readFaces a.P b.left) b.project ⊆ Set.range S := by
    rintro _ ⟨i,rfl⟩
    exact hp ⟨i,(b.left_image i).symm⟩
  have hd (i : a.Faces) : (readFaces a.Q b.right i).relabel b.project ≠
      (readFaces a.P b.left i).relabel b.project := by
    rw [b.left_image,b.right_image]
    exact fun he => hq i (hp ⟨i,he.symm⟩)
  have hlen (i : a.Faces) : 3 ≤ (readFaces a.P b.left i).nodes.length := by
    obtain ⟨j,hj⟩ := hp (Set.mem_range_self i)
    rw [Simplify.length_of (b.left_image i),← hj]
    exact hl j
  obtain ⟨c,n,g,ψ,hg⟩ := simple_replacement b.lifted b.project hs hc hi hd hlen
  exact ⟨_,g,b.project ∘ ψ,hg.pair.1,hg.into,hg.outside,hg.color,hg.gray,hg.unique,hg.safe safe⟩

end UniqueShortestPaths
end
