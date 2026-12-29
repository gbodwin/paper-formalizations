import AllTwo.Tape
open Finset
namespace WA.Exec.Two
variable {V : Type} [LinearOrder V] [Fintype V]
local notation "n" => Fintype.card V

structure Output (V : Type) where
  centers : Finset V
  edges : List (Row V)

/-- Validate first, then return original edge rows in input order. -/
def run (L : List (Row V)) (rs : List (Finset V)) : Option (Output V) :=
  if h : Valid L then
    let o := solve (network L h) rs
    some ⟨o.centers,retain L o.graph⟩
  else none

theorem reject_iff (L : List (Row V)) (rs : List (Finset V)) :
    run L rs = none ↔ ¬Valid L := by
  unfold run
  split <;> simp_all

theorem run_spec {L : List (Row V)} {rs : List (Finset V)} {o : Output V}
    (e : run L rs = some o) :
    ∃ h : Valid L,
      let N := network L h
      let H := support o.edges
      o.centers = (solve N rs).centers ∧
      H = trial N o.centers ∧
      Valid o.edges ∧
      (∀ r ∈ o.edges, r ∈ L ∧ N.w r.key = r.weight) ∧
      Spans N.real H univ (2*N.real.W) ∧
      Independent.Preserves N.real H univ (2*N.real.W) ∧
      o.edges.length ≤ limit V ∧ o.edges.length^2 ≤ 16*n^3 := by
  unfold run at e
  split at e
  swap
  · contradiction
  next h =>
    let N := network L h
    let A := solve N rs
    obtain ⟨eq,le,sp,walk,sz⟩ := solve_spec N rs
    have valid := retained_valid h A.graph
    have ret : support (retain L A.graph) = A.graph := retain_support (L := L) sp.1
    have len : #(A.graph) = (retain L A.graph).length := by
      have l : #(support (retain L A.graph)) = (retain L A.graph).length := by
        simp only [support,List.toFinset_card_of_nodup valid.1,List.length_map]
      rwa [ret] at l
    have same : o = ⟨A.centers,retain L A.graph⟩ := (Option.some.inj e).symm
    subst o
    refine ⟨h,?_⟩
    dsimp only
    rw [ret,← len]
    exact ⟨rfl,eq,valid,fun r hr => ⟨(retain_iff.mp hr).1,price_eq h (retain_iff.mp hr).1⟩,
      sp,walk,le,sz.trans (by apply le_of_eq; ring)⟩

variable {L : List (Row V)} {rs : List (Finset V)} {o : Output V} {x y : V}
/-- Read the returned rows as an independent weighted graph. No reference to
the input weight function is needed to measure distances in this graph. -/
theorem readback (h : Valid L) (out : Valid o.edges) (e : run L rs = some o) (x y : V) :
    let G := (network L h).real
    let D := (network o.edges out).real
    (Reach D x y ↔ Reach G x y) ∧
    (Reach G x y → dist G x y ≤ dist D x y ∧ dist D x y ≤ dist G x y + 2*G.W) := by
  obtain ⟨_,_,_,_,incl,sp,_⟩ := run_spec e
  let N := network L h
  let M := network o.edges out
  have sub : M.E ⊆ N.E := sp.1
  have eq : ∀ f ∈ M.E, M.w f = N.w f := by
    intro f hf
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    exact (price_eq out hr).trans (incl r hr).2.symm
  have upper (reach : Reach N.real x y) :
      Can M.real M.E x y (dist N.real x y + 2*N.real.W) :=
    (cost_transfer sub eq).mpr (sp.2 (x,y) (mem_univ _) reach)
  have lower {a : ℝ} (p : Can M.real M.E x y a) :
      Can N.real N.E x y a := ((cost_transfer sub eq).mp p).mono sub
  constructor
  · exact ⟨fun ⟨_,p⟩ => ⟨_,lower p⟩,fun reach => ⟨_,upper reach⟩⟩
  intro reach
  exact ⟨(lower (exactRoute ⟨_,upper reach⟩)).lower,(upper reach).lower⟩

theorem readback_computed (h : Valid L) (out : Valid o.edges) (e : run L rs = some o) (x y : V) :
    let N := network L h
    let M := network o.edges out
    match shortest N N.E x y, shortest M M.E x y with
    | none, none => True
    | some p, some r => p.cost ≤ r.cost ∧ r.cost ≤ p.cost + 2*N.peak
    | _, _ => False := by
  obtain ⟨reach,le⟩ := readback h out e x y
  intro N M
  cases p : shortest N N.E x y with
  | none =>
    have q : shortest M M.E x y = none := (unreachable (Subset.refl _)).mpr
      (fun t => ((unreachable (Subset.refl _)).mp p) (reach.mp t))
    rw [q]
    exact True.intro
  | some u =>
    obtain ⟨_,path⟩ := sound (Subset.refl _) p
    have hr : Reach N.real x y := ⟨_,path.zero⟩
    obtain ⟨_,route⟩ := reach.mpr hr
    obtain ⟨v,q,_⟩ := complete (N := M) (F := M.E) route
    rw [q]
    have b : (u.cost:ℝ) ≤ v.cost ∧ (v.cost:ℝ) ≤ u.cost + 2*(N.peak:ℝ) := by
      rw [(original p).1,(original q).1]
      exact le hr
    change u.cost ≤ v.cost ∧ v.cost ≤ u.cost + 2*N.peak
    exact_mod_cast b


end WA.Exec.Two
