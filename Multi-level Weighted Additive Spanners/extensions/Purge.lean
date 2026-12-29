import Cycle
namespace MLWAS.Continuous.Original.Flow
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {G : Graph V} {H : Edges V} {x y z : V}
  {A P : Finset (V × V)} {d : ℝ}

/-- Ordered simple path with exact directed support. The fresh first
    vertex is distinct from the end and absent from all remaining arcs. -/
inductive Chain : V → V → Finset (V × V) → Prop
  | nil (x : V) : Chain x x ∅
  | cons {x z y : V} {P : Finset (V × V)} : x ≠ y → x ≠ z → (∀ e ∈ P, x ≠ e.1 ∧ x ≠ e.2) →
      Chain z y P → Chain x y (insert (x,z) P)

theorem Chain.balance (p : Chain x y P) : Balance P x y := by
  induction p with
  | nil => simp [Balance,outD,inD]
  | @cons x z y P _ _ no _ ih =>
    have n : (x,z) ∉ P := fun h => (no _ h).1 rfl
    intro i
    have h := ih i
    unfold outD inD at *
    rw [sum_insert n,sum_insert n]
    dsimp
    omega

theorem take_chain (sub : H ⊆ G.E) (ar : Arcs H A x y) :
    ∃ P ⊆ A, Chain x y P := by
  induction A using Finset.strongInductionOn generalizing x with
  | _ A ih =>
    by_cases eq : x = y
    · subst x
      exact ⟨_,empty_subset _,.nil _⟩
    have ex : ∃ z, (x,z) ∈ A := by
      by_contra! no
      have a : outD A x = 0 := by
        refine sum_eq_zero fun ⟨u,v⟩ h => ?_
        exact ite_eq_right (show x ≠ u by rintro rfl; exact no v h)
      have b := ar.1 x
      simp [a,eq] at b
    obtain ⟨z,h⟩ := ex
    have ne : x ≠ z := by
      intro e
      subst z
      exact G.loopless x (sub (ar.2.2 _ h).1)
    have drop : Arcs H (A.erase (x,z)) z y := by
      refine ⟨?_,?_,?_⟩
      · intro i
        have a := ar.1 i
        unfold outD inD at *
        rw [← add_sum_erase _ _ h,← add_sum_erase _ (fun e : V × V => if i = e.2 then 1 else 0) h] at a
        dsimp at a
        omega
      · intro i
        exact le_trans (sum_le_sum_of_subset (erase_subset _ _)) (ar.2.1 i)
      intro e he
      have b := ar.2.2 _ (mem_of_mem_erase he)
      exact ⟨b.1,fun a => b.2 (mem_of_mem_erase a)⟩
    obtain ⟨P,inc,q⟩ := ih _ (erase_ssubset h) drop
    refine ⟨_,insert_subset h (inc.trans (erase_subset _ _)),.cons eq ne ?_ q⟩
    have left : outD (A.erase (x,z)) x = 0 := by
      have k := ar.2.1 x
      unfold outD at *
      rw [← add_sum_erase _ _ h] at k
      simp only [ite_true] at k
      omega
    have right : inD (A.erase (x,z)) x = 0 := by
      have k := drop.1 x
      simpa [eq,ne,left] using k.symm
    intro e he
    constructor
    · intro f
      have k : 1 ≤ outD (A.erase (x,z)) x := by
        unfold outD
        rw [← add_sum_erase _ _ (inc he),ite_eq_left f]
        omega
      omega
    · intro f
      have k : 1 ≤ inD (A.erase (x,z)) x := by
        unfold inD
        rw [← add_sum_erase _ _ (inc he),ite_eq_left f]
        omega
      omega

theorem purge (sub : H ⊆ G.E) (ar : Arcs H A x y) :
    ∃ P ⊆ A, Chain x y P ∧ Arcs H P x y ∧ length G P ≤ length G A ∧
      (∀ i, outD (A \ P) i = inD (A \ P) i) ∧
      (P ≠ A → length G P < length G A) := by
  obtain ⟨P,inc,p⟩ := take_chain sub ar
  have pos : ∀ e ∈ A, 0 < G.w s(e.1,e.2) :=
    fun e h => (G.bounds _ (sub (ar.2.2 e h).1)).1
  refine ⟨P,inc,p,⟨p.balance,fun i => le_trans (sum_le_sum_of_subset inc) (ar.2.1 i),?_⟩,?_,?_,?_⟩
  · intro e he
    have a := ar.2.2 e (inc he)
    exact ⟨a.1,fun q => a.2 (inc q)⟩
  · exact sum_le_sum_of_subset_of_nonneg inc (fun e he _ => (pos e he).le)
  · intro i
    have k := ar.1 i
    have b := p.balance i
    unfold outD inD at *
    rw [← sum_sdiff inc,← sum_sdiff inc (f:=fun e : V × V => if i = e.2 then 1 else 0)] at k
    omega
  intro ne
  unfold length
  rw [← sum_sdiff inc]
  exact lt_add_of_pos_left _ (sum_pos (fun e m => pos e (mem_sdiff.mp m).1)
    (sdiff_nonempty.mpr (fun h => ne (Subset.antisymm inc h))))

/-- Any family of given certificates can be pruned pointwise, retaining
    all installation decisions, level constraints and objective. -/
def Certificates (G : Graph V) (S : ℕ → Finset V) (β : V → V → ℝ) (L : ℕ)
    (R : ℕ → Edges V) (F : ℕ → V → V → Finset (V × V)) :=
  (∀ i < L, R i ⊆ G.E ∧ ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → (∃ d, Walk G G.E x y d) →
      Arcs (R i) (F i x y) x y ∧ ∀ d, Walk G G.E x y d → length G (F i x y) ≤ d + β x y) ∧
  (∀ i, i+1 < L → R (i+1) ⊆ R i)

def Pruned (G : Graph V) (S : ℕ → Finset V) (β : V → V → ℝ) (L : ℕ)
    (R : ℕ → Edges V) (F : ℕ → V → V → Finset (V × V)) :=
  Certificates G S β L R F ∧ ∀ i < L, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y →
    (∃ d, Walk G G.E x y d) → Chain x y (F i x y)

variable {S : ℕ → Finset V} {β : V → V → ℝ} {L : ℕ} {R : ℕ → Edges V}
  {F : ℕ → V → V → Finset (V × V)}

theorem prune_all (h : Certificates G S β L R F) :
    ∃ Q, Pruned G S β L R Q ∧ ∀ i x y, Q i x y ⊆ F i x y := by
  have ex (i : ℕ) (x y : V) : ∃ P ⊆ F i x y, i < L → x ∈ S i → y ∈ S i → x ≠ y →
      (∃ d, Walk G G.E x y d) → Chain x y P ∧ Arcs (R i) P x y ∧
      ∀ d, Walk G G.E x y d → length G P ≤ d + β x y := by
    by_cases q : i < L ∧ x ∈ S i ∧ y ∈ S i ∧ x ≠ y ∧ (∃ d, Walk G G.E x y d)
    · obtain ⟨hi,a,b,n,r⟩ := q
      obtain ⟨ar,u⟩ := (h.1 i hi).2 x a y b n r
      obtain ⟨P,inc,c,k,v,_⟩ := purge (h.1 i hi).1 ar
      exact ⟨P,inc,fun _ _ _ _ _ => ⟨c,k,fun d p => v.trans (u d p)⟩⟩
    exact ⟨∅,empty_subset _,fun hi a b n r => (q ⟨hi,a,b,n,r⟩).elim⟩
  choose Q inc ok using ex
  exact ⟨Q,⟨⟨fun i hi => ⟨(h.1 i hi).1,fun x a y b n r => (ok i x y hi a b n r).2⟩,h.2⟩,
    fun i hi x a y b n r => (ok i x y hi a b n r).1⟩,inc⟩

theorem path_iff : (∃ Q, Pruned G S β L R Q) ↔ Multi G S β L R := by
  constructor
  · rintro ⟨Q,⟨h,_⟩⟩
    exact ⟨fun i hi => ⟨(h.1 i hi).1,fun x a y b n r =>
      ⟨_,(h.1 i hi).2 x a y b n r⟩⟩,h.2⟩
  intro h
  have ex (i : ℕ) (x y : V) : ∃ P, i < L → x ∈ S i → y ∈ S i → x ≠ y →
      (∃ d, Walk G G.E x y d) → Arcs (R i) P x y ∧
      ∀ d, Walk G G.E x y d → length G P ≤ d + β x y := by
    by_cases q : i < L ∧ x ∈ S i ∧ y ∈ S i ∧ x ≠ y ∧ (∃ d, Walk G G.E x y d)
    · obtain ⟨hi,a,b,n,r⟩ := q
      obtain ⟨P,v⟩ := (h.1 i hi).2 x a y b n r
      exact ⟨P,fun _ _ _ _ _ => v⟩
    exact ⟨∅,fun hi a b n r => (q ⟨hi,a,b,n,r⟩).elim⟩
  choose F ok using ex
  have cert : Certificates G S β L R F :=
    ⟨fun i hi => ⟨(h.1 i hi).1,fun x a y b => ok i x y hi a b⟩,h.2⟩
  obtain ⟨Q,v,_⟩ := prune_all cert
  exact ⟨Q,v⟩

theorem pruned_costs (h : Antitone S) (G : Graph V) (β : V → V → ℝ)
    (pos : ∀ x y, 0 ≤ β x y) (L v : ℕ) :
    (∃ R, (∃ Q, Pruned G S β L R Q) ∧ objective G L R = v) ↔
    (∃ R, Feasible (system G S h β pos) L R ∧ cost L R = v) := by
  simp only [path_iff]
  exact costs_iff h G β pos L v
end
end MLWAS.Continuous.Original.Flow
