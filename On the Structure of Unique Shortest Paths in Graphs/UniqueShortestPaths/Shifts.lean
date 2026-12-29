import UniqueShortestPaths.Directed
import UniqueShortestPaths.Shadow
import Mathlib.Data.List.Rotate

/-! Author-approved correction of 1.17 and 4.8. Use Definition 4.7
for both systems. Each can have its own topological order. -/
noncomputable section
namespace UniqueShortestPaths
open List
open scoped Classical
variable {I J V : Type*}

def Acyclic (P : I → Path V) :=
  ∃ o : LinearOrder V, ∀ i, (P i).nodes.Pairwise o.lt

def Shifts (P : I → Path V) (Q : J → Path V) :=
  ∀ j, ∃ i, (P i).nodes ~r (Q j).nodes

namespace Shift
variable {p q : Path V}

def ring (p : Path V) := p.sides ++ [(p.target,p.source)]

theorem zipped (p : Path V) (x : V) :
    zipWith Prod.mk p.nodes (p.nodes.tail ++ [x]) = p.sides ++ [(p.target,x)] := by
  induction p with
  | last a => rfl
  | step a p ih =>
    rw [Path.nodes,tail_cons,Path.sides,cons_append,Path.target,← ih]
    cases p <;> rfl

theorem cyclic (p : Path V) :
    ring p = zipWith Prod.mk p.nodes (p.nodes.rotate 1) := by
  rw [ring,← zipped]
  cases p <;> simp [Path.nodes,Path.source]

theorem perm (h : p.nodes ~r q.nodes) : ring p ~ ring q := by
  rw [cyclic,cyclic]
  obtain ⟨n,hn⟩ := h
  apply IsRotated.perm
  refine ⟨n,?_⟩
  rw [zipWith_rotate_distrib _ _ _ _ (by simp),rotate_rotate,Nat.add_comm 1,
    ← rotate_rotate,hn]

variable [LinearOrder V]

def up (p : Path V) := p.nodes.Pairwise (· < ·)

theorem forward (h : up p) : ∀ e ∈ p.sides, e.1 < e.2 := by
  induction p with
  | last => simp [Path.sides]
  | step a p ih =>
    obtain ⟨ha,ht⟩ := pairwise_cons.mp h
    intro e he
    rcases mem_cons.mp he with rfl|he
    · exact ha _ p.source_mem
    exact ih ht _ he

theorem ascent (h : ∀ e ∈ p.sides, e.1 < e.2) : up p := by
  induction p with
  | last => exact pairwise_singleton _ _
  | step a p ih =>
    have ht := ih (fun e he => h _ (mem_cons_of_mem _ he))
    apply pairwise_cons.mpr
    refine ⟨?_,ht⟩
    have ha : a < p.source := h _ mem_cons_self
    cases p with
    | last b => simpa [Path.nodes,Path.source] using ha
    | step b p =>
      intro x hx
      rcases mem_cons.mp hx with rfl|hx
      · exact ha
      exact lt_trans ha ((pairwise_cons.mp ht).1 x hx)

theorem backward (h : up p) : ¬ p.target < p.source := by
  cases p with
  | last a => exact lt_irrefl _
  | step a p => exact not_lt_of_gt ((pairwise_cons.mp h).1 _ p.target_mem)

theorem cut (p : Path V) : ∃ q : Path V, p.nodes ~r q.nodes ∧ ¬ q.target < q.source := by
  have hn : p.nodes.toFinset.Nonempty := ⟨p.source,mem_toFinset.mpr p.source_mem⟩
  obtain ⟨x,hx,hm⟩ := p.nodes.toFinset.exists_min_image id hn
  obtain ⟨l,r,he⟩ := append_of_mem (mem_toFinset.mp hx)
  obtain ⟨q,hq⟩ := Shadow.asPath (show (x :: r) ++ l ≠ [] by simp)
  have hr : p.nodes ~r q.nodes := by rw [he,← hq]; exact isRotated_append
  have hs : q.source = x := by
    have ht := (Shadow.ends q).1
    rw [← hq] at ht
    exact Option.some.inj ht.symm
  exact ⟨q,hr,by rw [hs]; exact not_lt_of_ge (hm _ (mem_toFinset.mpr (hr.mem_iff.mpr q.target_mem)))⟩

end Shift
end UniqueShortestPaths
end

/-! Closed word prices and counts, counted per occurrence. -/
noncomputable section
namespace UniqueShortestPaths.Shift
open List Finset
open scoped Classical
variable {I V : Type*} {P Q : I → Path V} {p q : Path V}

def bill (a : V × V → ℝ) (p : Path V) := ((ring p).map a).sum

theorem same (a : V × V → ℝ) (h : p.nodes ~r q.nodes) :
    bill a p = bill a q := ((perm h).map a).sum_eq

theorem balance [Fintype I] (b : Pairing P Q) (a : V × V → ℝ) :
    ∑ i, bill a (P i) = ∑ i, bill a (Q i) := by
  have e := Fintype.sum_equiv b.matchSide (fun s => a (label P s))
    (fun s => a (label Q s)) (fun s => congrArg a (b.same s))
  rw [Fintype.sum_sigma,Fintype.sum_sigma] at e
  simp only [label,Path.sum_get] at e
  simp only [bill,ring,map_append,List.sum_append,sum_add_distrib,b.finish,b.start,e]

theorem sides (b : Pairing P Q) {i : I} {e : V × V} (he : e ∈ (Q i).sides) :
    ∃ j, e ∈ (P j).sides := by
  obtain ⟨k,rfl⟩ := mem_iff_get.mp he
  let t : Side Q := ⟨i,k⟩
  exact ⟨_,mem_iff_get.mpr ⟨(b.swap.matchSide t).2,(b.swap.same t).symm⟩⟩

theorem closed (b : Pairing P Q) {i : I} {e : V × V} (he : e ∈ ring (Q i)) :
    ∃ j, e ∈ ring (P j) := by
  rcases mem_append.mp he with h|h
  · obtain ⟨j,hj⟩ := sides b h
    exact ⟨j,mem_append_left _ hj⟩
  exact ⟨i,mem_append_right _ (by rw [b.start,b.finish]; exact h)⟩

theorem unique (b : Pairing P Q) (h : Acyclic P) (i j : I)
    (he : (Q i).nodes ~r (P j).nodes) : Q i = P j := by
  obtain ⟨o,ho⟩ := h
  have hq : up (Q i) := by
    apply ascent
    intro e he
    obtain ⟨k,hk⟩ := sides b he
    exact forward (ho k) e hk
  exact Path.nodes_inj (he.perm.eq_of_pairwise
    (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim) (show (Q i).nodes.Pairwise (· < ·) from hq) (ho j))

variable [LinearOrder V]

def back (e : V × V) : ℝ := if e.1 < e.2 then 0 else 1

theorem count (h : up p) : bill back p = 1 := by
  have hz : p.sides.map back = p.sides.map (fun _ => (0 : ℝ)) :=
    map_congr_left fun e he => by simp [back,forward h e he]
  simp [bill,ring,hz,back,backward h]

theorem bound (h : ¬ p.target < p.source) :
    1 ≤ bill back p ∧ (bill back p = 1 → up p) := by
  have hsum : bill back p = (p.sides.map back).sum + 1 := by
    simp [bill,ring,show back (p.target,p.source) = 1 from by simp [back,h]]
  have hn : ∀ x ∈ p.sides.map back, 0 ≤ x := by
    intro x hx
    obtain ⟨e,_,rfl⟩ := mem_map.mp hx
    unfold back; split <;> norm_num
  rw [hsum]
  refine ⟨le_add_of_nonneg_left (List.sum_nonneg hn),fun he => ascent ?_⟩
  intro e hem
  have hh := List.single_le_sum hn _ (mem_map_of_mem (f := back) hem)
  by_contra h'
  rw [show back e = 1 from by simp [back,h']] at hh
  linarith

end UniqueShortestPaths.Shift
end

/-! Once there is a unique backward edge, charge that edge the
negative of the original prescribed optimum. A recut rival then
has a strictly positive total charge. -/
noncomputable section
namespace UniqueShortestPaths.Shift
open List
open scoped Classical
variable {J V : Type*} {S : J → Path V}
  {p : Path V} {E : Set (Arc V)} [Fintype V] {w : Vector V}

def atom (w : Vector V) (e : V × V) := edge e.1 e.2 ⬝ᵥ w

theorem side_cost (p : Path V) (w : Vector V) :
    (p.sides.map (fun e => atom w e)).sum = p.cost w := by
  induction p <;> simp_all [Path.sides,Path.cost,atom]

variable [LinearOrder V]

def price (S : J → Path V) (w : Vector V) (e : V × V) : ℝ :=
  if e.1 < e.2 then atom w e
  else if h : ∃ j, ((S j).target,(S j).source) = e then -(S h.choose).cost w else 0

theorem charge (hw : Realizes S E w) (h : up p) {j : J}
    (he : p.target = (S j).target) (hs : p.source = (S j).source) :
    bill (price S w) p = p.cost w - (S j).cost w := by
  have hp : p.sides.map (price S w) = p.sides.map (fun e => atom w e) :=
    map_congr_left fun e hem => by simp [price,forward h e hem]
  have hq : ∃ i, ((S i).target,(S i).source) = (p.target,p.source) :=
    ⟨j,Prod.ext he.symm hs.symm⟩
  obtain ⟨h1,h2⟩ := strong_regular (show Strong S from ⟨E,w,hw⟩)
  have hj := Prod.mk.inj hq.choose_spec
  have eq := h2.unique h1 hq.choose j (hj.2.trans hs) (hj.1.trans he)
  have hm : price S w (p.target,p.source) = -(S j).cost w := by
    unfold price
    split
    · exact ((backward h) ‹_›).elim
    exact congrArg (fun q : Path V => -q.cost w) eq
  simp [bill,ring,hp,side_cost,hm,sub_eq_add_neg]

theorem rival (hw : Realizes S E w) (hu : ∀ j, up (S j))
    (h : up p) (hm : ∀ e ∈ ring p, ∃ j, e ∈ ring (S j))
    (hd : ∀ j, p ≠ S j) : 0 < bill (price S w) p := by
  obtain ⟨j,hj⟩ := hm (p.target,p.source) (by simp [ring])
  rcases mem_append.mp hj with he|he
  · exact (backward h (forward (hu j) _ he)).elim
  obtain ⟨he,hs⟩ := Prod.mk.inj (mem_singleton.mp he)
  rw [charge hw h he hs]
  apply sub_pos.mpr
  apply (hw j).2 p _ hs he (hd j)
  rw [← p.relabel_id,Path.walk_sides]
  intro e hem
  obtain ⟨k,hk⟩ := hm e (mem_append_left _ hem)
  rcases mem_append.mp hk with hk|hk
  · exact (Path.walk_sides E id (S k)).mp (by rw [Path.relabel_id]; exact (hw k).1) e hk
  have ha := forward h e hem
  rw [mem_singleton.mp hk] at ha
  exact (backward (hu k) ha).elim

end UniqueShortestPaths.Shift
end
/-! The two acyclicity assumptions serve different purposes.
The first makes the new cut canonical. The second ensures that
recutting cannot cause a rival to equal a prescribed word. -/
noncomputable section
namespace UniqueShortestPaths
open List
open scoped Classical
variable {I J V : Type*} [Fintype V]

namespace Shift
open Finset
variable [Fintype I] [Nonempty I] {P Q S : I → Path V}

theorem impossible (b : Pairing P Q) (ha : Acyclic P) (hd : ∀ i, Q i ∉ Set.range P)
    (h : Strong S) (hs : Acyclic S) (hr : ∀ i, (S i).nodes ~r (P i).nodes) : False := by
  obtain ⟨E,w,hw⟩ := h
  obtain ⟨o,ho⟩ := hs
  choose R hR hback using fun i => cut (Q i)
  have sum (a : V × V → ℝ) : ∑ i, bill a (S i) = ∑ i, bill a (R i) := by
    exact (sum_congr rfl fun i _ => same a (hr i)).trans
      ((balance b a).trans (sum_congr rfl fun i _ => same a (hR i)))
  have asc (i : I) : up (R i) := by
    apply (bound (hback i)).2
    by_contra he
    have hlt : ∑ j, bill back (S j) < ∑ j, bill back (R j) := by
      refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ i,?_⟩
      · rw [count (ho j)]; exact (bound (hback j)).1
      rw [count (ho i)]
      exact lt_of_le_of_ne (bound (hback i)).1 (Ne.symm he)
    exact hlt.ne (sum back)
  apply (sum (price S w)).not_lt
  refine sum_lt_sum_of_nonempty univ_nonempty ?_
  intro i _
  rw [charge hw (ho i) (j := i) rfl rfl,sub_self]
  refine rival hw ho (asc i) ?_ ?_
  · intro e he
    obtain ⟨j,hj⟩ := closed b ((perm (hR i)).mem_iff.mpr he)
    exact ⟨j,(perm (hr j)).mem_iff.mpr hj⟩
  intro j eq
  have eq' := hR i
  rw [eq] at eq'
  exact hd i ⟨j,(unique b ha i j (eq'.trans (hr j))).symm⟩

end Shift

/-- Approved correction of v3, Corollaries 1.17 and 4.8.
S and S' both admit topological orders. -/
theorem corrected_1_17_4_8 [Fintype J] {S : I → Path V} {T : J → Path V}
    (hs : Acyclic S) (h : Strong S) (ht : Acyclic T) (hr : Shifts S T) :
    Strong T ↔ Consistent T := by
  refine ⟨fun h' => (strong_regular h').2,fun hc => ?_⟩
  have simple (j : J) : (T j).Simple := by
    obtain ⟨i,hi⟩ := hr j
    exact hi.nodup_iff.mp ((strong_regular h).1 i)
  by_contra hn
  obtain ⟨g,hp,hq⟩ := sew_witness simple hc hn
  choose k hk using fun i => hp (Set.mem_range_self i)
  choose t hrot using fun i => hr (k i)
  obtain ⟨o,ho⟩ := ht
  have ha : Acyclic g.P := ⟨o,fun i => by rw [← hk i]; exact ho _⟩
  have hd (i : g.Faces) : g.Q i ∉ Set.range g.P := fun h' => hq i (hp h')
  obtain ⟨r,hu⟩ := hs
  obtain ⟨E,w,hw⟩ := h
  exact Shift.impossible (S := S ∘ t) g.pairing ha hd
    ⟨E,w,fun i => hw (t i)⟩ ⟨r,fun i => hu (t i)⟩
    (fun i => by rw [← hk i]; exact hrot i)

end UniqueShortestPaths
end
