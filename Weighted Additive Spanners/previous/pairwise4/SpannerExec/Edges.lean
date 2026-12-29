import SpannerExec.Refinement
open Finset
namespace WA.Exec

/-- One oriented presentation of an unordered edge with its rational weight. -/
structure Row (V : Type) where
  src : V
  dst : V
  weight : ℚ

variable {V : Type} [LinearOrder V]

def Row.key (r : Row V) := s(r.src,r.dst)

def support (L : List (Row V)) := (L.map Row.key).toFinset

def price (L : List (Row V)) (e : Sym2 V) : ℚ :=
  match L with
  | [] => 0
  | r::rs => if r.key = e then r.weight else price rs e

def Valid (L : List (Row V)) : Prop :=
  (L.map Row.key).Nodup ∧ ∀ r ∈ L, r.src ≠ r.dst ∧ 0 < r.weight

instance validDec (L : List (Row V)) : Decidable (Valid L) := by
  unfold Valid
  infer_instance

theorem price_eq {L : List (Row V)} (h : Valid L) {r : Row V} (mem : r ∈ L) :
    price L r.key = r.weight := by
  induction L with
  | nil => simp at mem
  | cons x xs ih =>
    have nd := List.nodup_cons.mp h.1
    rcases List.mem_cons.mp mem with rfl|mem
    · simp [price]
    have ne : x.key ≠ r.key := fun eq => nd.1 (List.mem_map.mpr ⟨_,mem,eq.symm⟩)
    rw [price,ite_eq_right ne]
    exact ih ⟨nd.2,fun z hz => h.2 _ (List.mem_cons_of_mem _ hz)⟩ mem

def network (L : List (Row V)) (h : Valid L) : Network V where
  E := support L
  w := price L
  pos := by
    intro e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [price_eq h hr]
    exact (h.2 _ hr).2

def retain (L : List (Row V)) (A : Ed V) := L.filter fun r => decide (r.key ∈ A)

theorem retain_iff {L : List (Row V)} {A : Ed V} {r : Row V} :
    r ∈ retain L A ↔ r ∈ L ∧ r.key ∈ A := by simp [retain]

theorem retain_support {L : List (Row V)} {A : Ed V} (h : A ⊆ support L) :
    support (retain L A) = A := by
  ext e
  constructor
  · intro he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact (retain_iff.mp hr).2
  intro he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (h he))
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,retain_iff.mpr ⟨hr,he⟩,rfl⟩)

theorem retained_valid {L : List (Row V)} (h : Valid L) (A : Ed V) : Valid (retain L A) :=
  ⟨(List.filter_sublist (p := fun r : Row V => decide (r.key ∈ A)) (l := L) |>.map Row.key).nodup h.1,
   fun _ hr => h.2 _ (retain_iff.mp hr).1⟩

structure Answer (V : Type) where
  edges : List (Row V)
  log : List (Receipt V)

variable [Fintype V]

def run (L : List (Row V)) (S : Finset V) : Option (Answer V) :=
  if h : Valid L then
    let O := solve (network L h) S
    some ⟨retain L O.graph,O.purchases⟩
  else none

theorem reject_iff (L : List (Row V)) (S : Finset V) :
    run L S = none ↔ ¬Valid L := by
  unfold run
  split <;> simp_all

theorem run_spec (L : List (Row V)) (S : Finset V) (R : Answer V)
    (returned : run L S = some R) :
    ∃ h : Valid L,
      let N := network L h
      let F := initial N (degree #S)
      let H := support R.edges
      Valid R.edges ∧
      (∀ r ∈ R.edges, r ∈ L ∧ N.w r.key = r.weight) ∧
      Initialized N.real F (degree #S) ∧
      Legal N S F H R.log ∧
      History N.real S F H R.log.length ∧
      Spans N.real H (S ×ˢ S) (4*N.real.W) ∧
      Independent.Preserves N.real H (S ×ˢ S) (4*N.real.W) ∧
      R.edges.length^2 ≤ (14 * Fintype.card V)^2 * #S ∧
      R.log.length ≤ L.length - #F ∧
      R.log.length * degree #S ≤ 6*Fintype.card V*#S := by
  unfold run at returned
  split at returned
  swap
  · contradiction
  next h =>
    let N := network L h
    let O := solve N S
    obtain ⟨init,trace,hist,_,sub,span,walk,bound,cap,charge⟩ := solve_spec N S
    have valid := retained_valid h O.graph
    have ret : support (retain L O.graph) = O.graph := retain_support (L := L) sub
    have len : (retain L O.graph).length = #O.graph := by
      have eq : #(support (retain L O.graph)) = (retain L O.graph).length := by
        simp only [support,List.toFinset_card_of_nodup valid.1,List.length_map]
      rw [ret] at eq
      exact eq.symm
    have orig : #N.E = L.length := by
      change #(support L) = _
      simp only [support,List.toFinset_card_of_nodup h.1,List.length_map]
    have same : R = ⟨retain L O.graph,O.purchases⟩ := (Option.some.inj returned).symm
    subst R
    refine ⟨h,?_⟩
    dsimp only
    rw [ret,len,← orig]
    exact ⟨valid,fun r hr => ⟨(retain_iff.mp hr).1,price_eq h (retain_iff.mp hr).1⟩,
      init,trace,hist,span,walk,bound,cap,charge⟩


end WA.Exec
