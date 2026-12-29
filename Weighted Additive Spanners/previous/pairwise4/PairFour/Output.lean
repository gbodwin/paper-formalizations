import PairFour.Cores
open Finset
namespace WA.Exec.Demand
open Four (remaining remain_iff remain_eq)
variable {V : Type} [LinearOrder V] [Fintype V]
local notation "n" => Fintype.card V

structure Output (V : Type) where
  edges : List (Row V)
  rounds : List (Stage V)

def run (L : List (Row V)) (P : Finset (V × V)) (C : Tape V) : Option (Output V) :=
  if h : Valid L then
    let ss := stages (network L h) #P P C
    some ⟨retain L (join ss),ss⟩
  else none

theorem reject_iff (L : List (Row V)) (P : Finset (V × V)) (C : Tape V) :
    run L P C = none ↔ ¬Valid L := by
  unfold run
  split <;> simp_all

variable {L : List (Row V)} {P : Finset (V × V)} {C : Tape V} {o : Output V}

theorem run_spec (e : run L P C = some o) :
    ∃ h : Valid L,
      let N := network L h
      let H := support o.edges
      Legal N P C o.rounds ∧ H = join o.rounds ∧ Valid o.edges ∧
      (∀ r ∈ o.edges, r ∈ L ∧ N.w r.key = r.weight) ∧
      Spans N.real H P (4*N.real.W) ∧
      Independent.Preserves N.real H P (4*N.real.W) ∧
      o.edges.length^7 ≤ (12*coeff C*n)^7*#P^2 := by
  unfold run at e
  split at e
  swap
  · contradiction
  next h =>
    let N := network L h
    let ss := stages N #P P C
    obtain ⟨legal,sp,walk,sz⟩ := solve_spec N P C
    have valid := retained_valid h (join ss)
    have ret : support (retain L (join ss)) = join ss := retain_support (L := L) sp.1
    have len : #(join ss) = (retain L (join ss)).length := by
      have l : #(support (retain L (join ss))) = (retain L (join ss)).length := by
        simp only [support,List.toFinset_card_of_nodup valid.1,List.length_map]
      rwa [ret] at l
    have same : o = ⟨retain L (join ss),ss⟩ := (Option.some.inj e).symm
    subst o
    refine ⟨h,?_⟩
    dsimp only
    rw [ret,← len]
    exact ⟨legal,rfl,valid,fun r hr => ⟨(retain_iff.mp hr).1,price_eq h (retain_iff.mp hr).1⟩,
      sp,walk,sz⟩

theorem deterministic (e : run L P [] = some o) :
    o.edges.length^7 ≤ (691956*n)^7*#P^2 := by
  obtain ⟨_,_,_,_,_,_,_,sz⟩ := run_spec e
  exact sz

theorem any_tape (e : run L P C = some o) :
    o.edges.length^7 ≤ (4840416*n)^7*#P^2 := by
  obtain ⟨_,_,_,_,_,_,_,sz⟩ := run_spec e
  have le : 12*coeff C ≤ 4840416 := by unfold coeff; split <;> decide
  exact sz.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ le) _))

theorem theorem8 (e : run L P C = some o) :
    o.edges.length^7 ≤ (453003300*n)^7*#P^2 :=
  (any_tape e).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (by decide : 4840416 ≤ 453003300)) _))

/-- Read the returned rows as an independent weighted graph. No reference to
the input weight function is needed to measure distances in this graph. -/
theorem readback (h : Valid L) (out : Valid o.edges) (e : run L P C = some o) (x y : V) (mem : (x,y) ∈ P) :
    let G := (network L h).real
    let D := (network o.edges out).real
    (Reach D x y ↔ Reach G x y) ∧
    (Reach G x y → dist G x y ≤ dist D x y ∧ dist D x y ≤ dist G x y + 4*G.W) := by
  obtain ⟨_,_,_,_,incl,sp,_⟩ := run_spec e
  let N := network L h
  let M := network o.edges out
  have sub : M.E ⊆ N.E := sp.1
  have eq : ∀ f ∈ M.E, M.w f = N.w f := by
    intro f hf
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    exact (price_eq out hr).trans (incl r hr).2.symm
  have upper (reach : Reach N.real x y) :
      Can M.real M.E x y (dist N.real x y + 4*N.real.W) :=
    (cost_transfer sub eq).mpr (sp.2 (x,y) mem reach)
  have lower {a : ℝ} (p : Can M.real M.E x y a) :
      Can N.real N.E x y a := ((cost_transfer sub eq).mp p).mono sub
  constructor
  · exact ⟨fun ⟨_,p⟩ => ⟨_,lower p⟩,fun reach => ⟨_,upper reach⟩⟩
  intro reach
  exact ⟨(lower (exactRoute ⟨_,upper reach⟩)).lower,(upper reach).lower⟩

theorem readback_computed (h : Valid L) (out : Valid o.edges) (e : run L P C = some o) (x y : V) (mem : (x,y) ∈ P) :
    let N := network L h
    let M := network o.edges out
    match shortest N N.E x y, shortest M M.E x y with
    | none, none => True
    | some p, some r => p.cost ≤ r.cost ∧ r.cost ≤ p.cost + 4*N.peak
    | _, _ => False := by
  obtain ⟨reach,le⟩ := readback h out e x y mem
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
    have b : (u.cost:ℝ) ≤ v.cost ∧ (v.cost:ℝ) ≤ u.cost + 4*(N.peak:ℝ) := by
      rw [(original p).1,(original q).1]
      exact le hr
    change u.cost ≤ v.cost ∧ v.cost ≤ u.cost + 4*N.peak
    exact_mod_cast b


end WA.Exec.Demand
