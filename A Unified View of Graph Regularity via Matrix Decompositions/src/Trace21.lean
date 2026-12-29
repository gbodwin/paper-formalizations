import Coordinates21
noncomputable section
open scoped Classical
open Finset
namespace Greedy
variable {V I : Type} [Fintype V] [Fintype I]

abbrev Probe (V : Type) := (V → ℝ) × (V → ℝ)
def allP (V : Type) : Probe V := (unit V,unit V)
def probe (U W : Family I V) (i : I) (s : ℝ) : Probe V :=
  (band (U.u i) s,band (W.u i) s)
def dict (U W : Family I V) (s : Finset I) : Set (Probe V) :=
  {p | p = allP V ∨ ∃ i ∈ s, p = probe U W i 1 ∨ p = probe U W i (-1)}

def space (F : Set (Probe V)) := Submodule.span ℝ ((fun p : Probe V => tile p.1 p.2) '' F)
def Projection (A : Mat V) (F : Set (Probe V)) (X : Mat V) :=
  X ∈ space F ∧ ∀ p ∈ F, val (A-X) p.1 p.2 = 0

inductive Trace (A : Mat V) : Set (Probe V) → Mat V → ℕ → ℝ → ℝ → Prop
  | nil : Trace A ∅ 0 0 0 0
  | more {F X n e m} (prev : Trace A F X n e m) (p : Probe V) (Y : Mat V) (t : ℝ)
      (best : Maximal (A-X) p.1 p.2 t) (proj : Projection A (insert p F) Y) :
      Trace A (insert p F) Y (n+1) (e + sqNorm (Y-X))
        (if n = 0 then sqNorm (Y-X) else min m (sqNorm (Y-X)))

omit [Fintype V] in
theorem member {F : Set (Probe V)} {p : Probe V} (hp : p ∈ F) : tile p.1 p.2 ∈ space F :=
  Submodule.subset_span (Set.mem_image_of_mem _ hp)

variable (U W : Family I V) (a : I → ℝ) (c : ℝ) (s : Finset I)
omit [Fintype I] in
theorem spanning {F : Set (Probe V)} (h : dict U W s ⊆ F) : doneP U W a c s ∈ space F := by
  have z : J V ∈ space F := member (p:=allP V) (h (.inl rfl))
  apply (space F).add_mem ((space F).smul_mem _ z)
  apply (space F).sum_mem
  intro i hi
  apply (space F).smul_mem
  rw [pairIdentity]
  exact (space F).sub_mem ((space F).add_mem
    ((space F).smul_mem _ (member (p:=probe U W i 1) (h (.inr ⟨i,hi,.inl rfl⟩))))
    ((space F).smul_mem _ (member (p:=probe U W i (-1)) (h (.inr ⟨i,hi,.inr rfl⟩))))) z

theorem done_proj : Projection (input U W a c) (dict U W s) (doneP U W a c s) := by
  refine ⟨spanning U W a c s (Set.Subset.rfl),fun p hp => ?_⟩
  have e := doneOrth U W a c s
  rcases hp with rfl|⟨i,hi,rfl|rfl⟩
  · exact e.1
  · exact e.2 i hi _
  · exact e.2 i hi _

variable [Nonempty V]
theorem part_proj (i : I) (hi : i ∉ s) :
    Projection (input U W a c) (insert (probe U W i 1) (dict U W s)) (partP U W a c s i) := by
  let F := insert (probe U W i 1) (dict U W s)
  have old : dict U W s ⊆ F := Set.subset_insert _ _
  have z : J V ∈ space F := member (p:=allP V) (old (.inl rfl))
  have t : cut U W i 1 ∈ space F := member (p:=probe U W i 1) (Set.mem_insert _ _)
  refine ⟨(space F).add_mem (spanning U W a c s old)
    ((space F).smul_mem _ ((space F).sub_mem ((space F).smul_mem _ t) ((space F).smul_mem _ z))),
    fun p hp => ?_⟩
  have e := partOrth U W a c s i hi
  rcases hp with rfl|rfl|⟨j,hj,rfl|rfl⟩
  · exact e.2.1
  · exact e.1
  · exact e.2.2 j hj _
  · exact e.2.2 j hj _

omit [Fintype I] [Nonempty V] in
theorem enlarge (i : I) :
    insert (probe U W i (-1)) (insert (probe U W i 1) (dict U W s)) =
      dict U W (insert i s) := by
  ext p
  simp only [dict,Set.mem_insert_iff,Set.mem_ofPred_eq,mem_insert]
  constructor
  · rintro (e|e|e|⟨j,hj,g⟩)
    · exact .inr ⟨i,.inl rfl,.inr e⟩
    · exact .inr ⟨i,.inl rfl,.inl e⟩
    · exact .inl e
    · exact .inr ⟨j,.inr hj,g⟩
  · rintro (e|⟨j,hj,g⟩)
    · exact .inr (.inr (.inl e))
    rcases hj with rfl|hj
    · exact g.elim (fun a => .inr (.inl a)) (fun a => .inl a)
    · exact .inr (.inr (.inr ⟨j,hj,g⟩))

theorem run (hc : 4 ≤ c) (ha : ∀ i, |a i| ≤ 3) (hs : ∀ i ∈ s, a i = 3) :
    Trace (input U W a c) (dict U W s) (doneP U W a c s)
      (1+2*s.card) (c^2 + 9*s.card) (if s.card=0 then c^2 else 3) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : insert (allP V) (∅ : Set (Probe V)) = dict U W ∅ := by ext; simp [dict]
    have z := done_proj U W a c ∅
    rw [← e] at z
    obtain ⟨b,k⟩ := start U W a c (by linarith) (fun i => (ha i).trans (by linarith))
    have h := (Trace.nil (A:=input U W a c)).more (allP V) _ c (by rw [sub_zero]; exact b) z
    simpa [e,k] using h
  | @insert i s hi ih =>
    have x := hs i (mem_insert_self _ _)
    have z := ih fun j hj => hs j (mem_insert_of_mem hj)
    obtain ⟨u,v⟩ := choosePair U W a c s i hi (by rw [x];norm_num)
      (fun j _ => (ha j).trans x.ge)
    have zz := z.more (probe U W i 1) _ _ u (part_proj U W a c s i hi)
    have p := done_proj U W a c (insert i s)
    rw [← enlarge] at p
    have t := zz.more (probe U W i (-1)) _ _ v p
    rw [enlarge,step1,step2 U W a c s i hi,x] at t
    rw [card_insert_of_notMem hi,Nat.cast_succ,ite_eq_right (by omega)]
    have h : 1 + 2 * s.card ≠ 0 := by omega
    rw [ite_eq_right h,ite_eq_right (by omega)] at t
    have e : min (if s.card=0 then c^2 else 3) (3^2 * (1/3:ℝ)) = 3 := by
      split
      · rw [min_eq_right (by nlinarith)]; norm_num
      · norm_num
    rw [e,min_eq_left (by norm_num)] at t
    convert t using 1; ring

end Greedy
