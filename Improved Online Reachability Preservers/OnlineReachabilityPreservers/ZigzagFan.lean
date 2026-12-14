import OnlineReachabilityPreservers.ZigzagChoice

/-! Attach decreasing continuations to every ordered pair that admits a
short return. The landing and every row used by the return can be absent
from the pruned family. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.DescendingReturn
open Finset Detour OrderedExpansion HalfCrossing
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows kept : Fin p → List (Fin n)}
  {i : Fin p} {x y : Fin n}

def Loop (rows : Fin p → List (Fin n)) (h : ℕ) (i : Fin p) (x y : Fin n) :=
  Before rows i x y ∧ ∃ l, Route rows y x l ∧ l.Nodup ∧ i ∉ l ∧ l.length ≤ h

theorem attach (ok : HalfBridgeFree (Before rows) 6) (hit : Loop rows h i x y) (many : Supply rows h D L i y) :
    ∃ (l : List (Fin p)) (j : Fin D ↪ Fin p) (z : Fin D → Fin L ↪ Fin n)
      (a : Fin D → Fin L → Fin D ↪ Fin p), i ∉ l ∧
      ∀ d b e, Record rows h i (j d) (a d b e) x y (z d b) l := by
  obtain ⟨step,m,route,nd,off,len⟩ := hit
  obtain ⟨l,S,sub,_,small,walk⟩ := route.reserve_vertices
  have bound := sub.length_le.trans len
  have fee := (List.toFinset_card_le _).trans bound
  obtain ⟨j,wide⟩ := DescendingReturn.choose ok step many _ _ fee (small.trans len)
  choose z next using fun d => (wide d).2.2.2.2
  choose a last using fun d b => Twin.external ok (next d b).2.1 (next d b).2.2 i _ fee
  refine ⟨l,j,z,a,fun hit => off (sub.subset hit),?_⟩
  intro d b e
  obtain ⟨miss,lt,front,away,_⟩ := wide d
  obtain ⟨outside,edge,_⟩ := next d b
  obtain ⟨skip,_,on,prev,clear,absent⟩ := last d b e
  refine ⟨step,edge,on,lt,prev,?_,nd.sublist sub,bound,
    fun m => skip (List.mem_toFinset.mpr m),fun m => miss (List.mem_toFinset.mpr m),
    front,clear,away,absent⟩
  exact walk.mono (fun _ _ _ e => e) (fun _ _ m eq => outside (eq ▸ m))

open scoped Classical in
noncomputable def pairs (rows kept : Fin p → List (Fin n)) (h : ℕ) :=
  (univ : Finset (Fin p × Fin n × Fin n)).filter fun t =>
    t.2.2 ∈ kept t.1 ∧ Loop rows h t.1 t.2.1 t.2.2

open scoped Classical in
noncomputable def keys (rows kept : Fin p → List (Fin n)) (h : ℕ) :=
  (univ : Finset (Fin n × Fin p)).filter fun e =>
    ∃ i j y z, y ∈ kept i ∧ Loop rows h i e.1 y ∧ j < i ∧ e.2 < j ∧
      Before rows j y z ∧ z ∈ rows e.2

theorem subset_bound (ok : HalfBridgeFree (Before rows) (h+4)) (large : 2 ≤ h)
    (rich : ∀ i y, y ∈ kept i → Supply rows h D L i y)
    (B : Finset (Fin p × Fin n × Fin n)) (K : Finset (Fin n × Fin p))
    (inside : B ⊆ pairs rows kept h)
    (cover : ∀ t ∈ B, ∀ j a z, j < t.1 → a < j → Before rows j t.2.2 z → z ∈ rows a →
      (t.2.1,a) ∈ K) : B.card * D * L * D ≤ (4*h)^2 * K.card := by
  classical
  have data (t : B) := (mem_filter.mp (inside t.property)).2
  choose l j z a off all using fun t => attach (fun _ le => ok (le.trans (by omega))) (data t).2 (rich _ _ (data t).1)
  let T := ((↥B × Fin D) × Fin L) × Fin D
  let i : T → Fin p := fun t => t.1.1.1.val.1
  let x : T → Fin n := fun t => t.1.1.1.val.2.1
  let y : T → Fin n := fun t => t.1.1.1.val.2.2
  let J : T → Fin p := fun ⟨⟨⟨t,d⟩,_⟩,_⟩ => j t d
  let Z : T → Fin n := fun ⟨⟨⟨t,d⟩,b⟩,_⟩ => z t d b
  let A : T → Fin p := fun ⟨⟨⟨t,d⟩,b⟩,e⟩ => a t d b e
  have inj : ∀ q r, i q = i r → J q = J r → A q = A r →
      x q = x r → y q = y r → Z q = Z r → q = r := by
    rintro ⟨⟨⟨t,d⟩,b⟩,e⟩ ⟨⟨⟨t',d'⟩,b'⟩,e'⟩ hi hj ha hx hy hz
    have same : t = t' := Subtype.ext (Prod.ext hi (Prod.ext hx hy))
    subst t'
    obtain rfl := (j t).injective hj
    obtain rfl := (z t d).injective hz
    rw [(a t d b).injective ha]
  have hit : ∀ q, (x q,A q) ∈ K := by
    rintro ⟨⟨⟨t,d⟩,b⟩,e⟩
    have w := all t d b e
    exact cover t.val t.property _ _ _ w.down w.endLt w.mid w.on
  simpa only [T,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using
    count ok (by omega) i J A x y Z (fun q => l q.1.1.1)
      (fun q => all _ _ _ _) (fun q => off _) inj _ hit

theorem expand (ok : HalfBridgeFree (Before rows) (h+4)) (large : 2 ≤ h)
    (rich : ∀ i y, y ∈ kept i → Supply rows h D L i y) :
    (pairs rows kept h).card * D * L * D ≤ (4*h)^2 * (keys rows kept h).card := by
  classical
  apply subset_bound ok large rich _ _ (Subset.refl _)
  intro t m j a z down last step on
  obtain ⟨hit,back⟩ := (mem_filter.mp m).2
  exact mem_filter.mpr ⟨mem_univ _,_,_,_,_,hit,back,down,last,step,on⟩

end OnlineReachabilityPreservers.DescendingReturn
