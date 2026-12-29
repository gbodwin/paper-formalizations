import SpannerExec.Edges
open Finset
namespace WA.Exec

variable {V : Type} [LinearOrder V] {N M : Network V}
    {x y : V} {a : ℝ} {F : Ed V}

omit [LinearOrder V] in
theorem walk_transfer {w u : Sym2 V → ℝ} (eq : ∀ e ∈ F, w e = u e)
    (p : Independent.Walk w F x y a) : Independent.Walk u F x y a := by
  induction p with
  | empty => exact .empty _
  | cons e _ ih =>
    rw [eq _ e]
    exact .cons e ih

omit [LinearOrder V] in
theorem cost_transfer (sub : M.E ⊆ N.E) (eq : ∀ e ∈ M.E, M.w e = N.w e) :
    Can M.real M.E x y a ↔ Can N.real M.E x y a := by
  have same : ∀ e ∈ M.E, M.real.w e = N.real.w e :=
    fun e h => congrArg (fun t : ℚ => (t:ℝ)) (eq e h)
  constructor
  · intro h
    obtain ⟨_,le,p⟩ := Independent.fromCan h
    exact (Independent.toCan sub (walk_transfer same p)).weaken le
  intro h
  obtain ⟨_,le,p⟩ := Independent.fromCan h
  exact (Independent.toCan (G := M.real) Subset.rfl
    (walk_transfer (fun e h => (same e h).symm) p)).weaken le

variable [Fintype V] {L : List (Row V)} {R : Answer V} {S : Finset V}

/-- Read the returned rows as an independent weighted graph. No reference to
the input weight function is needed to measure distances in this graph. -/
theorem readback (h : Valid L) (out : Valid R.edges) (e : run L S = some R)
    (hx : x ∈ S) (hy : y ∈ S) :
    let G := (network L h).real
    let D := (network R.edges out).real
    (Reach D x y ↔ Reach G x y) ∧
    (Reach G x y → dist G x y ≤ dist D x y ∧ dist D x y ≤ dist G x y + 4*G.W) := by
  obtain ⟨_,_,incl,_,_,_,sp,_⟩ := run_spec _ _ _ e
  let N := network L h
  let M := network R.edges out
  have sub : M.E ⊆ N.E := sp.1
  have eq : ∀ f ∈ M.E, M.w f = N.w f := by
    intro f hf
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    exact (price_eq out hr).trans (incl r hr).2.symm
  have upper (reach : Reach N.real x y) :
      Can M.real M.E x y (dist N.real x y + 4*N.real.W) :=
    (cost_transfer sub eq).mpr (sp.2 (x,y) (mem_product.mpr ⟨hx,hy⟩) reach)
  have lower {a : ℝ} (p : Can M.real M.E x y a) :
      Can N.real N.E x y a := ((cost_transfer sub eq).mp p).mono sub
  constructor
  · exact ⟨fun ⟨_,p⟩ => ⟨_,lower p⟩,fun reach => ⟨_,upper reach⟩⟩
  intro reach
  exact ⟨(lower (exactRoute ⟨_,upper reach⟩)).lower,(upper reach).lower⟩

theorem readback_computed (h : Valid L) (out : Valid R.edges) (e : run L S = some R)
    (hx : x ∈ S) (hy : y ∈ S) :
    let N := network L h
    let M := network R.edges out
    match shortest N N.E x y, shortest M M.E x y with
    | none, none => True
    | some p, some r => p.cost ≤ r.cost ∧ r.cost ≤ p.cost + 4*N.peak
    | _, _ => False := by
  obtain ⟨reach,le⟩ := readback h out e hx hy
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


end WA.Exec
