import UniqueShortestPaths.Support

/-! Weighted reduced systems in §§2.3 and 3.2. A nonnegative coefficient
function records exactly the positive weights on its support. The finite
universe contains all simple paths, and cycles with no repeated internal
vertex. The missing diagonal two-node cycle is trivial and cannot be reduced. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V I : Type*}

abbrev Atom (V : Type*) := {p : Path V // p.Simple ∨ p.Circuit}
abbrev Weights (V : Type*) := Atom V → ℝ

instance atomFintype [Fintype V] : Fintype (Atom V) := by
  letI : Finite (Atom V) := by
    change Finite ↥({p : Path V | p.Simple} ∪ {p : Path V | p.Circuit} : Set (Path V))
    exact Set.Finite.union (s := {p : Path V | p.Simple}) (t := {p : Path V | p.Circuit}) Path.finite_simple Path.finite_circuits
  exact Fintype.ofFinite _

def Path.ends (p : Path V) := edge p.source p.target

def paths (P : I → Atom V) : I → Path V := fun i => (P i).val

theorem atom_proper (p : Atom V) : p.val.Proper := by
  rcases p with ⟨p,h|⟨a,q,rfl,h,_,hs⟩⟩
  · exact Path.simple_proper h
  · exact ⟨h,Path.simple_proper hs⟩

theorem long_distinct {p : Path V} (hp : p.Simple) (hl : 3 ≤ p.nodes.length) :
    p.source ≠ p.target := by
  cases p with
  | last a => simp [Path.nodes] at hl
  | step a p =>
    intro h
    exact (List.nodup_cons.mp hp).1 (show a ∈ p.nodes by
      change a = p.target at h
      rw [h]; exact p.target_mem)

theorem same_end {p q : Path V} {e : Arc V} (h : 0 < p.ends e) (h' : 0 < q.ends e) :
    p.source = q.source ∧ p.target = q.target := by
  simp only [Path.ends,edge_apply] at h h'
  split at h <;> split at h' <;> simp_all

def point (p : Atom V) : Weights V := fun q => if q = p then 1 else 0

def tally [Fintype I] (P : I → Atom V) : Weights V := ∑ i, point (P i)

theorem point_nn (p q : Atom V) : 0 ≤ point p q := by unfold point; split <;> simp

theorem tally_nn [Fintype I] (P : I → Atom V) : 0 ≤ tally P := by
  intro q
  simp only [tally,Finset.sum_apply,Pi.zero_apply]
  exact sum_nonneg fun i _ => point_nn _ _

theorem tally_pos [Fintype I] {P : I → Atom V} {q : Atom V} :
    0 < tally P q ↔ ∃ i, P i = q := by
  simp only [tally,Finset.sum_apply]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    simp [point,fun i => Ne.symm (hn i)] at h
  · rintro ⟨i,rfl⟩
    exact sum_pos' (fun _ _ => point_nn _ _) ⟨i,mem_univ i,by simp [point]⟩

variable [Fintype V]

def total (g : Path V → Vector V) : Weights V →ₗ[ℝ] Vector V where
  toFun W := ∑ p, W p • g p.val
  map_add' a b := by simp [add_smul,sum_add_distrib]
  map_smul' a b := by simp [smul_sum,mul_smul]

abbrev load := total (V := V) Path.flow
abbrev demand := total (V := V) Path.ends
abbrev boundary := total (V := V) Path.boundary

theorem total_def (g : Path V → Vector V) (W : Weights V) :
    total g W = ∑ p, W p • g p.val := rfl

@[simp] theorem total_point (g : Path V → Vector V) (p : Atom V) :
    total g (point p) = g p.val := by simp [total_def,point,ite_smul]

theorem total_tally [Fintype I] (g : Path V → Vector V) (P : I → Atom V) :
    total g (tally P) = ∑ i, g (P i).val := by simp [tally,map_sum]

theorem boundary_eq (W : Weights V) : boundary W = load W - demand W := by
  simp only [boundary,load,demand,total_def,Path.boundary,Path.ends,smul_sub,sum_sub_distrib]

theorem total_nn {W : Weights V} (hn : 0 ≤ W) {g : Path V → Vector V}
    (hg : ∀ p, 0 ≤ g p) : 0 ≤ total g W := by
  intro e
  rw [total_def,Finset.sum_apply]
  exact sum_nonneg (fun p _ => mul_nonneg (hn p) (hg p.val e))

theorem total_pos {W : Weights V} (hn : 0 ≤ W) {g : Path V → Vector V}
    (hg : ∀ p, 0 ≤ g p) (e : Arc V) :
    0 < total g W e ↔ ∃ p, 0 < W p ∧ 0 < g p.val e := by
  rw [total_def,Finset.sum_apply]
  constructor
  · intro h
    by_contra hn'
    push Not at hn'
    apply h.not_ge
    refine sum_nonpos fun p _ => ?_
    change W p * g p.val e ≤ 0
    rcases (show 0 ≤ W p from hn p).eq_or_lt with h0|hp
    · simp [← h0]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (hn' p hp)
  · rintro ⟨p,hp,he⟩
    exact sum_pos' (fun q _ => mul_nonneg (hn q) (hg q.val e))
      ⟨p,mem_univ p,mul_pos hp he⟩

omit [Fintype V] in
theorem ends_nn (p : Path V) : 0 ≤ p.ends := edge_nonneg _ _

/-- Skip-freeness for nontrivial semisimple systems. No arc can be used
both consecutively and as an endpoint pair. -/
def Separate (W : Weights V) := ∀ e, 0 < load W e → demand W e = 0

def Covered (W : Weights V) :=
  ∀ v : V, ∃ e : Arc V, 0 < load W e ∧ (v = e.val.1 ∨ v = e.val.2)

structure Reduced (W : Weights V) : Prop where
  nn : 0 ≤ W
  long : ∀ p, 0 < W p → 3 ≤ p.val.nodes.length
  covered : Covered W
  separate : Separate W

theorem Reduced.split {A B : Weights V} (ha : Reduced A) (hb : Reduced B)
    (h : boundary A = boundary B) : load A = load B ∧ demand A = demand B := by
  rw [boundary_eq,boundary_eq] at h
  have he : load A = load B := by
    funext e
    have hx := congrFun h e
    simp only [Pi.sub_apply] at hx
    have a : 0 ≤ load A e := total_nn ha.nn Path.nonneg e
    have b : 0 ≤ load B e := total_nn hb.nn Path.nonneg e
    have c : 0 ≤ demand A e := total_nn ha.nn ends_nn e
    have d : 0 ≤ demand B e := total_nn hb.nn ends_nn e
    rcases a.eq_or_lt with h1|h1 <;> rcases b.eq_or_lt with h2|h2
    · exact h1.symm.trans h2
    · linarith [hb.separate e h2]
    · linarith [ha.separate e h1]
    · linarith [ha.separate e h1,hb.separate e h2]
  rw [he] at h
  exact ⟨he,sub_right_injective h⟩

end UniqueShortestPaths
