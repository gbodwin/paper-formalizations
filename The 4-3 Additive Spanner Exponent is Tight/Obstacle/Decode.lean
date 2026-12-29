import Obstacle.Paths

/-! The serialized structure is a list of chain rows and a list of requests.
A chain names all its vertices by offsets. Clique membership depends only
on the recorded endpoints. Deletions use the recorded turn list. -/
namespace Obstacle
open AdditiveLB AdditiveLB.Base AdditiveLB.Exact SimpleGraph

structure Request (U Q : Type) (k : ℕ) where
  label : Q × Q
  disabled : Bool
  ends : Node U Q k × Node U Q k
  path : List (Arc U Q k)
  turns : List (Node U Q k × Node U Q k)

structure Output (U Q : Type) (k : ℕ) where
  rows : List (Arc U Q k × (Outer U × Outer U))
  queries : List (Request U Q k)

variable {U Q : Type} {k : ℕ} (B : Base U Q k) (hk : 0 < k)
variable (A : Table (Arc U Q k)) (R : Table (Q × Q)) (cut : Q × Q → Bool)

def request (r : Q × Q) : Request U Q k :=
  ⟨r,cut r,terminals B r hk,route B r,changes B r⟩

def emit : Output U Q k :=
  ⟨A.rows.map (fun a ↦ (a,origin B a,dest B a)),R.rows.map (request B hk cut)⟩

def generate (d k m : ℕ) (h : 0 < k) (mask : Labels d k m → Bool) :
    Output (V d k m) (P d k m) k :=
  emit (Box.build d k m h) h (arcs d k m) (demands d k m) mask

def Output.deleted (g : Output U Q k) :=
  (g.queries.filter Request.disabled).flatMap Request.turns

def maskSet : Set (Q × Q) := {r | cut r = true}

theorem deleted_exact (e : Sym2 (Node U Q k)) :
    e ∈ (emit B hk A R cut).deleted.map edge ↔ e ∈ removed B (maskSet cut) := by
  simp only [Output.deleted,emit,List.mem_map,List.mem_flatMap,List.mem_filter]
  constructor
  · rintro ⟨z,⟨q,⟨⟨r,_,rfl⟩,h⟩,t⟩,rfl⟩
    exact ⟨r,h,(changes_exact B r _).mp (List.mem_map.mpr ⟨z,t,rfl⟩)⟩
  · rintro ⟨r,h,t⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ((changes_exact B r _).mpr t)
    exact ⟨z,⟨_,⟨⟨r,R.complete r,rfl⟩,h⟩,hz⟩,rfl⟩

variable [DecidableEq U] [DecidableEq Q]

set_option synthInstance.maxSize 1024 in
def Output.direct (g : Output U Q k) (x y : Node U Q k) : Bool :=
  let c := g.rows.lookup x.1
  let d := g.rows.lookup y.1
  decide ((x.1 = y.1 ∧ x.2.val+1 = y.2.val) ∨
    (x = left x.1 ∧ y = left y.1 ∧ c.map Prod.fst = d.map Prod.fst) ∨
    (x = right x.1 ∧ y = right y.1 ∧ c.map Prod.snd = d.map Prod.snd) ∨
    (x = right x.1 ∧ y = left y.1 ∧ c.map Prod.snd = d.map Prod.fst))

def Output.blocked (g : Output U Q k) (x y : Node U Q k) : Bool :=
  g.deleted.any (fun t ↦ decide ((x = t.1 ∧ y = t.2) ∨ (x = t.2 ∧ y = t.1)))

def Output.adj (g : Output U Q k) (x y : Node U Q k) : Bool :=
  decide (x ≠ y) && (g.direct x y || g.direct y x) && !g.blocked x y

theorem lookup (a : Arc U Q k) :
    (emit B hk A R cut).rows.lookup a = some (origin B a,dest B a) :=
  List.lookup_graph (fun b ↦ (origin B b,dest B b)) (A.complete a)

theorem direct_iff (x y : Node U Q k) :
    (emit B hk A R cut).direct x y = true ↔ Link B Set.univ x y := by
  simp only [Output.direct,lookup,Option.map_some,Option.some.injEq,decide_eq_true_eq]
  constructor
  · rintro (⟨e,h⟩|⟨p,q,h⟩|⟨p,q,h⟩|⟨p,q,h⟩)
    · exact .step x y e h
    · exact p.symm ▸ q.symm ▸ (Link.start x.1 y.1 h : Link B Set.univ _ _)
    · exact p.symm ▸ q.symm ▸ (Link.finish x.1 y.1 h : Link B Set.univ _ _)
    · exact p.symm ▸ q.symm ▸ (Link.turn x.1 y.1 h (Set.mem_univ _) : Link B Set.univ _ _)
  · intro h
    cases h with
    | step _ _ e t => exact .inl ⟨e,t⟩
    | start _ _ t => exact .inr (.inl ⟨rfl,rfl,t⟩)
    | finish _ _ t => exact .inr (.inr (.inl ⟨rfl,rfl,t⟩))
    | turn _ _ t _ => exact .inr (.inr (.inr ⟨rfl,rfl,t⟩))

theorem blocked_iff (x y : Node U Q k) :
    (emit B hk A R cut).blocked x y = true ↔ s(x,y) ∈ removed B (maskSet cut) := by
  rw [← deleted_exact B hk A R cut]
  simp only [Output.blocked,List.any_eq_true,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨t,h,e⟩
    exact ⟨t,h,(Sym2.eq_iff.mpr e).symm⟩
  · rintro ⟨t,h,e⟩
    exact ⟨t,h,Sym2.eq_iff.mp e.symm⟩

theorem adj_iff (x y : Node U Q k) :
    (emit B hk A R cut).adj x y = true ↔ (paper B (maskSet cut)).Adj x y := by
  simp only [Output.adj,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    direct_iff,Bool.not_eq_true',← Bool.not_eq_true,blocked_iff,paper,deleteEdges_adj]
  rfl

/-- Optional materialization of oriented adjacency. Each undirected edge has
two output orientations. -/
def explicit (d k m : ℕ) (h : 0 < k) (mask : Labels d k m → Bool) :=
  let n := (vertices d k m).rows
  let g := generate d k m h mask
  (n.product n).filter (fun z ↦ g.adj z.1 z.2)

theorem explicit_spec (d k m : ℕ) (h : 0 < k) (mask : Labels d k m → Bool)
    (x y : Nodes d k m) :
    (x,y) ∈ explicit d k m h mask ↔
      (paper (Box.build d k m h) (maskSet mask)).Adj x y := by
  unfold explicit
  exact List.mem_filter.trans (and_iff_right (List.mem_product.mpr
    ⟨(vertices d k m).complete x,(vertices d k m).complete y⟩) |>.trans
      (adj_iff _ _ (arcs d k m) (demands d k m) _ _ _))

theorem explicit_size (d k m : ℕ) (h : 0 < k) (mask : Labels d k m → Bool) :
    (explicit d k m h mask).Nodup ∧ (explicit d k m h mask).length ≤ (nCount d k m)^2 := by
  unfold explicit
  let t := vertices d k m
  refine ⟨(t.unique.product t.unique).filter _,(List.length_filter_le _ _).trans ?_⟩
  change (t.rows ×ˢ t.rows).length ≤ _
  unfold t
  rw [List.length_product,(counts d k m).2.2.2.2,pow_two]

end Obstacle
