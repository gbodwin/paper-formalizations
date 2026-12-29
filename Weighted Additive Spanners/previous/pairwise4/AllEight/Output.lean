import AllEight.Tape
open Finset
namespace WA.Exec.Eight
variable {V : Type} [LinearOrder V] [Fintype V] {p : Policy}
local notation "n" => Fintype.card V

structure Output (V : Type) where
  centers : Finset V
  edges : List (Row V)
  core : List (Row V)
  log : List (Receipt V)

def run (p : Policy) (L : List (Row V)) (rs : List (Finset V)) : Option (Output V) :=
  if h : Valid L then
    let o := solve p (network L h) rs
    some ⟨o.centers,retain L o.graph,retain L o.core.graph,o.core.purchases⟩
  else none

theorem reject_iff (p : Policy) (L : List (Row V)) (rs : List (Finset V)) :
    run p L rs = none ↔ ¬Valid L := by
  unfold run
  split <;> simp_all

variable {L : List (Row V)} {rs : List (Finset V)} {o : Output V}

theorem run_spec (e : run p L rs = some o) :
    ∃ h : Valid L,
      let N := network L h
      let H := support o.edges
      let R := o.centers
      let B := support o.core
      let F := initial N (degree #R)
      R = (solve p N rs).centers ∧
      H = Two.stars N R ∪ links N R ∪ B ∧
      Valid o.edges ∧
      (∀ r ∈ o.edges, r ∈ L ∧ N.w r.key = r.weight) ∧
      Spans N.real H univ (8*N.real.W) ∧
      Independent.Preserves N.real H univ (8*N.real.W) ∧
      o.edges.length ≤ limit p V ∧ o.edges.length^3 ≤ (2*coeff p*n)^3*n ∧
      Valid o.core ∧ B = (Exec.solve N R).graph ∧
      Legal N R F B o.log ∧ History N.real R F B o.log.length ∧
      Spans N.real B (R ×ˢ R) (4*N.real.W) ∧
      #B^2 ≤ (7*n)^2*#R ∧ o.log.length * degree #R ≤ 6*n*#R := by
  unfold run at e
  split at e
  swap
  · contradiction
  next h =>
    let N := network L h
    let A := solve p N rs
    obtain ⟨eq,core,le,sp,walk,sz⟩ := solve_spec p N rs
    have valid := retained_valid h A.graph
    have ret : support (retain L A.graph) = A.graph := retain_support (L := L) sp.1
    have len : #(A.graph) = (retain L A.graph).length := by
      have l : #(support (retain L A.graph)) = (retain L A.graph).length := by
        simp only [support,List.toFinset_card_of_nodup valid.1,List.length_map]
      rwa [ret] at l
    have same : o = ⟨A.centers,retain L A.graph,retain L A.core.graph,A.core.purchases⟩ :=
      (Option.some.inj e).symm
    subst o
    refine ⟨h,?_⟩
    dsimp only
    change A.core = Exec.solve N A.centers at core
    obtain ⟨_,trace,hist,_,sub,good,_,_,_,paid⟩ := Exec.solve_spec N A.centers
    rw [ret,← len,core,retain_support (L := L) sub]
    exact ⟨rfl,eq,valid,fun r hr => ⟨(retain_iff.mp hr).1,price_eq h (retain_iff.mp hr).1⟩,
      sp,walk,le,sz,retained_valid h _,rfl,trace,hist,good,charge_size N A.centers,paid⟩

theorem strict_size (e : run .strict L rs = some o) :
    o.edges.length^3 ≤ (18*n)^3*n := by
  obtain ⟨_,_,_,_,_,_,_,_,sz,_⟩ := run_spec e
  exact sz

theorem reference_size (e : run .reference L rs = some o) :
    o.edges.length^3 ≤ (32*n)^3*n := by
  obtain ⟨_,_,_,_,_,_,_,_,sz,_⟩ := run_spec e
  exact sz

/-- Read the returned rows as an independent weighted graph. No reference to
the input weight function is needed to measure distances in this graph. -/
theorem readback (h : Valid L) (out : Valid o.edges) (e : run p L rs = some o) (x y : V) :
    let G := (network L h).real
    let D := (network o.edges out).real
    (Reach D x y ↔ Reach G x y) ∧
    (Reach G x y → dist G x y ≤ dist D x y ∧ dist D x y ≤ dist G x y + 8*G.W) := by
  obtain ⟨_,_,_,_,incl,sp,_⟩ := run_spec e
  let N := network L h
  let M := network o.edges out
  have sub : M.E ⊆ N.E := sp.1
  have eq : ∀ f ∈ M.E, M.w f = N.w f := by
    intro f hf
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    exact (price_eq out hr).trans (incl r hr).2.symm
  have upper (reach : Reach N.real x y) :
      Can M.real M.E x y (dist N.real x y + 8*N.real.W) :=
    (cost_transfer sub eq).mpr (sp.2 (x,y) (mem_univ _) reach)
  have lower {a : ℝ} (p : Can M.real M.E x y a) :
      Can N.real N.E x y a := ((cost_transfer sub eq).mp p).mono sub
  constructor
  · exact ⟨fun ⟨_,p⟩ => ⟨_,lower p⟩,fun reach => ⟨_,upper reach⟩⟩
  intro reach
  exact ⟨(lower (exactRoute ⟨_,upper reach⟩)).lower,(upper reach).lower⟩

theorem readback_computed (h : Valid L) (out : Valid o.edges) (e : run p L rs = some o) (x y : V) :
    let N := network L h
    let M := network o.edges out
    match shortest N N.E x y, shortest M M.E x y with
    | none, none => True
    | some p, some r => p.cost ≤ r.cost ∧ r.cost ≤ p.cost + 8*N.peak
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
    have b : (u.cost:ℝ) ≤ v.cost ∧ (v.cost:ℝ) ≤ u.cost + 8*(N.peak:ℝ) := by
      rw [(original p).1,(original q).1]
      exact le hr
    change u.cost ≤ v.cost ∧ v.cost ≤ u.cost + 8*N.peak
    exact_mod_cast b


end WA.Exec.Eight
