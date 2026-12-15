import OnlineReachabilityPreservers.ZoneBerylPack

/-! Counting the three choices at every rejected position by a single vertex and one reserved row. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beryl
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open Crest Arc
variable {mid : Fin p → List (Fin n)} {C : Finset (Fin p)}

theorem product (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4))
    (rich : Rich rows mid C (D+1)) (c : Core mid core h)
    (ok : ∀ i u, u ∈ core i → i ∈ wide mid L u)
    (B : Finset (Cell n p)) (fit : ∀ t ∈ B, Eligible mid (D+1) L t)
    (skip : ∀ t ∈ B, ∃ x, Reject mid core h t.1 t.2 x) :
    B.card * D * L * D ≤ n*p := by
  have six : HalfBridgeFree (Before rows) 6 := fun _ k => free (by omega)
  have full : Core rows core h := ⟨ss,fun i => (c.sub i).trans (rich.sub i),c.clean⟩
  choose x hx using fun t : B => skip t t.property
  choose f hf using fun t : B => pack ss six rich c ok (hx t) (fit t t.property).2
  choose g hg using fun t d => hf t d
  choose r hr using fun t d k => hg t d k
  let key : ((↥B × Fin D) × Fin L) × Fin D → Fin n × Fin p :=
    fun ⟨⟨⟨t,d⟩,k⟩,s⟩ => (x t,r t d k s)
  have inj : Function.Injective key := by
    rintro ⟨⟨⟨t,d⟩,k⟩,s⟩ ⟨⟨⟨u,e⟩,m⟩,j⟩ eq
    obtain ⟨left,right⟩ : x t = x u ∧ r t d k s = r u e m j := Prod.mk.inj eq
    have mark := hr u e m j
    rw [← left,← right] at mark
    obtain ⟨a,b,jj,zz⟩ := (hr t d k s).unique full free mark
    have same : t = u := Subtype.ext (Prod.ext a b)
    subst u
    have := (f t).injective jj
    subst e
    have := (g t d).injective zz
    subst m
    rw [(r t d k).injective right]
  simpa using Fintype.card_le_of_injective key inj

theorem reduce (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4)) (D L : ℕ) :
    ∃ core B, Core rows core h ∧ B*D*L*D ≤ n*p ∧
      6*(∑ i, (rows i).length) ≤ 7*((∑ i, (core i).length) + (p*L+n*(D+1)) + B)
        + 42*(n*(2*(D+1)+1)) := by
  obtain ⟨C,mid,rich,start⟩ := clip ss (fun _ k => free (by omega)) (D+1)
  have nd (i) := (rich.sub i).nodup (ss i)
  obtain ⟨A,sub,pay,fit⟩ := window mid (D+1) L
  obtain ⟨S,inside,c,drop⟩ := greedy nd h A
  have ok (i u) (on : u ∈ view mid S i) : i ∈ wide mid L u :=
    (fit (i,u) (inside (member.mp on).2)).1
  refine ⟨view mid S,_,⟨ss,fun i => (c.sub i).trans (rich.sub i),c.clean⟩,
    product ss large free rich c ok _ (fun t m => fit t (mem_sdiff.mp m).1) drop,?_⟩
  rw [size nd (inside.trans sub)]
  rw [pieceIncidences_card nd univ] at pay
  have := card_sdiff_add_card_eq_card inside
  omega

end OnlineReachabilityPreservers.Detour.Beryl
