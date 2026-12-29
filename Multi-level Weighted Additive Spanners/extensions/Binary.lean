import Base
namespace MLWAS.Continuous.Original
open Finset
open scoped Classical
noncomputable section
namespace Flow
variable {V : Type} {G : Graph V} {H : Edges V} {x y z : V}
  {A : Finset (V × V)} {d j B : ℝ}

def outD (A : Finset (V × V)) (i : V) := ∑ e ∈ A, if i = e.1 then 1 else 0
def inD (A : Finset (V × V)) (i : V) := ∑ e ∈ A, if i = e.2 then 1 else 0
def length (G : Graph V) (A : Finset (V × V)) := ∑ e ∈ A, G.w s(e.1,e.2)
def Balance (A : Finset (V × V)) (x y : V) :=
  ∀ i, outD A i + (if i = y then 1 else 0) = inD A i + (if i = x then 1 else 0)

def Arcs (H : Edges V) (A : Finset (V × V)) (x y : V) :=
  Balance A x y ∧ (∀ i, outD A i ≤ 1) ∧
  ∀ e ∈ A, s(e.1,e.2) ∈ H ∧ (e.2,e.1) ∉ A

theorem length_nonneg (sub : H ⊆ G.E) (use : ∀ e ∈ A, s(e.1,e.2) ∈ H) :
    0 ≤ length G A := sum_nonneg fun e he => (G.bounds _ (sub (use e he))).1.le

theorem peel (inc : H ⊆ G.E) (bal : Balance A x y) (sub : ∀ e ∈ A, s(e.1,e.2) ∈ H) :
    ∃ k ≤ length G A, Walk G H x y k := by
  induction A using Finset.strongInductionOn generalizing x with
  | _ A ih =>
    by_cases eq : x = y
    · subst x; exact ⟨_,length_nonneg inc sub,.nil _⟩
    have ex : ∃ z, (x,z) ∈ A := by
      by_contra! no
      have a : outD A x = 0 := by
        refine sum_eq_zero fun ⟨u,v⟩ h => ?_
        exact ite_eq_right (show x ≠ u by rintro rfl; exact no v h)
      have b := bal x
      simp [a,eq] at b
    obtain ⟨z,h⟩ := ex
    have b : Balance (A.erase (x,z)) z y := by
      intro i
      have a := bal i
      unfold outD inD at *
      rw [← add_sum_erase _ _ h,← add_sum_erase _ (fun e : V × V => if i = e.2 then 1 else 0) h] at a
      dsimp at a
      omega
    obtain ⟨k,l,w⟩ := ih _ (erase_ssubset h) b (fun _ he => sub _ (mem_of_mem_erase he))
    refine ⟨_,?_,.cons (sub (x,z) h) w⟩
    unfold length at *
    rw [← add_sum_erase _ _ h]
    exact add_le_add le_rfl l

def Leads (G : Graph V) (H : Edges V) (A : Finset (V × V)) (y : V) (d : ℝ) :=
  ∀ e ∈ A, ∀ v, v = e.1 ∨ v = e.2 → ∃ k ≤ d, Walk G H v y k

theorem extract (sub : H ⊆ G.E) (path : Walk G H x y d)
    (minim : ∀ j, Walk G H x y j → d ≤ j) :
    ∃ A, Arcs H A x y ∧ length G A = d ∧ Leads G H A y d := by
  induction path with
  | nil =>
    exact ⟨∅,by simp [Arcs,Balance,outD,inD,length,Leads]⟩
  | @cons x z y j e p ih =>
    have pos := (G.bounds _ (sub e)).1
    have ne : x ≠ z := by
      intro eq; subst z; exact G.loopless x (sub e)
    obtain ⟨A,⟨bal,out,arcs⟩,len,lead⟩ := ih fun l r =>
      le_of_add_le_add_left (minim _ (.cons e r))
    have none : ∀ a ∈ A, x ≠ a.1 ∧ x ≠ a.2 := by
      intro a ha
      have v : ¬ (x = a.1 ∨ x = a.2) := by
        intro h
        obtain ⟨k,hk,w⟩ := lead a ha x h
        have := minim _ w
        linarith
      exact not_or.mp v
    have no : (x,z) ∉ A := fun h => (none _ h).1 rfl
    refine ⟨insert (x,z) A,⟨?_,?_,?_⟩,?_,?_⟩
    · intro i
      have h := bal i
      unfold outD inD at *
      rw [sum_insert no,sum_insert no]
      dsimp
      omega
    · intro i
      unfold outD
      rw [sum_insert no]
      by_cases t : i = x
      · subst i
        have a : outD A x = 0 := sum_eq_zero fun a h => ite_eq_right (none a h).1
        unfold outD at a
        simp [a]
      simpa [t,outD] using out i
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · refine ⟨e,?_⟩
        exact fun h => (mem_insert.mp h).elim (fun q => ne (congrArg Prod.snd q))
          (fun m => (none _ m).2 rfl)
      refine ⟨(arcs a ha).1,fun h => ?_⟩
      exact (mem_insert.mp h).elim (fun q => (none _ ha).2 (congrArg Prod.fst q.symm))
        (arcs a ha).2
    · unfold length at *
      rw [sum_insert no,len]
    · intro a ha v hv
      rcases mem_insert.mp ha with rfl|ha
      · rcases hv with rfl|rfl
        · exact ⟨_,le_rfl,.cons e p⟩
        exact ⟨_,le_add_of_nonneg_left pos.le,p⟩
      obtain ⟨_,h,q⟩ := lead _ ha v hv
      exact ⟨_,h.trans (le_add_of_nonneg_left pos.le),q⟩


def Model (G : Graph V) (H : Edges V) (B : ℝ) (x y : V) :=
  x ≠ y → (∃ k, Walk G G.E x y k) →
    ∃ A, Arcs H A x y ∧ ∀ d, Walk G G.E x y d → length G A ≤ d+B

theorem pair_iff (pos : 0 ≤ B) (sub : H ⊆ G.E) : Model G H B x y ↔ Covers G H B x y := by
  constructor
  · intro h d p
    by_cases eq : x = y
    · subst x; exact ⟨_,.nil _,add_nonneg (nonneg Subset.rfl p) pos⟩
    obtain ⟨A,⟨bal,_,use⟩,len⟩ := h eq ⟨d,p⟩
    obtain ⟨k,le,w⟩ := peel sub bal (fun e he => (use e he).1)
    exact ⟨_,w,le.trans (len d p)⟩
  · intro h _ reach
    obtain ⟨j,p⟩ := reach
    obtain ⟨l,q,_⟩ := h j p
    have ex : ∃ k, Walk G H x y k := ⟨_,q⟩
    obtain ⟨_,path,m⟩ := shortest sub ex
    obtain ⟨A,a,b,_⟩ := extract sub path m
    refine ⟨_,a,fun d w => ?_⟩
    obtain ⟨t,r,u⟩ := h d w
    exact b.le.trans ((m _ r).trans u)

variable {β : V → V → ℝ} {S : ℕ → Finset V} {L : ℕ} {R : ℕ → Edges V}

def Multi (G : Graph V) (S : ℕ → Finset V) (β : V → V → ℝ) (L : ℕ) (R : ℕ → Edges V) :=
  (∀ i < L, R i ⊆ G.E ∧ ∀ x ∈ S i, ∀ y ∈ S i, Model G (R i) (β x y) x y) ∧
  (∀ i, i+1 < L → R (i+1) ⊆ R i)

theorem multi_iff (h : Antitone S) (pos : ∀ x y, 0 ≤ β x y) :
    Multi G S β L R ↔ Feasible (system G S h β pos) L R := by
  constructor
  · rintro ⟨model,nest⟩
    refine ⟨fun i hi => ⟨(model i hi).1,fun x hx y hy =>
        (pair_iff (pos x y) (model i hi).1).mp ((model i hi).2 x hx y hy)⟩,?_⟩
    intro i j ij jl
    induction ij with
    | refl => exact Subset.rfl
    | @step j _ ih => exact (nest j jl).trans (ih (by omega))
  · rintro ⟨valid,nest⟩
    exact ⟨fun i hi => ⟨(valid i hi).1,fun x hx y hy =>
      (pair_iff (pos x y) (valid i hi).1).mpr ((valid i hi).2 x hx y hy)⟩,
      fun i hi => nest i _ (Nat.le_succ i) hi⟩

def objective (G : Graph V) (L : ℕ) (R : ℕ → Edges V) :=
  ∑ i ∈ range L, ∑ e ∈ G.E, if e ∈ R i then 1 else 0

theorem objective_eq (m : Multi G S β L R) : objective G L R = cost L R := by
  refine sum_congr rfl fun i hi => ?_
  have eq : (G.E.filter fun e => e ∈ R i) = R i := by
    ext e
    exact mem_filter.trans ⟨And.right,fun a => ⟨(m.1 i (mem_range.mp hi)).1 a,a⟩⟩
  rw [← sum_filter,eq]; simp

theorem costs_iff (h : Antitone S) (G : Graph V) (β : V → V → ℝ) (pos : ∀ x y, 0 ≤ β x y) (L v : ℕ) :
    (∃ R, Multi G S β L R ∧ objective G L R = v) ↔
    (∃ R, Feasible (system G S h β pos) L R ∧ cost L R = v) := by
  constructor
  · rintro ⟨R,m,rfl⟩
    exact ⟨_,(multi_iff h pos).mp m,(objective_eq m).symm⟩
  · rintro ⟨R,m,rfl⟩
    exact ⟨_,(multi_iff h pos).mpr m,objective_eq ((multi_iff h pos).mpr m)⟩
end Flow
end
end MLWAS.Continuous.Original
