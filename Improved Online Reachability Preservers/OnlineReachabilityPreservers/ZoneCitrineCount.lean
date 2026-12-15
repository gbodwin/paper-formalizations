import OnlineReachabilityPreservers.ZoneCitrineKey

/-! Every long return contributes a rectangular set of keys. The key sets are disjoint even for overlapping returns. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Citrine
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open Ledger

def Exits (rows core : Fin p → List (Fin n)) (D L : ℕ) :=
  ∀ i y, y ∈ core i → ∃ f : Fin D ↪ Fin p, ∀ d, core (f d) = [] ∧
    Single rows i (f d) y ∧ ∃ g : Fin L ↪ Fin n, ∀ t, Before rows (f d) y (g t) ∧
    ∃ c : Fin D ↪ Fin p, ∀ m, g t ∈ rows (c m) ∧ core (c m) = [] ∧
      Single rows (f d) (c m) (g t)

theorem records (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (core i).Sublist (rows i))
    (exits : Exits rows core D L) (long : Long core h L i y) :
    ∃ k : Fin L ↪ Fin n, ∀ s, ∃ f : Fin D ↪ Fin p, ∀ d, ∃ g : Fin L ↪ Fin n, ∀ t,
      ∃ c : Fin D ↪ Fin p, ∀ m, Record rows core h i (f d) (c m) (k s) y (g t) := by
  obtain ⟨x,a,xy,gap,ret,nd,off,len⟩ := long
  have simple := (sub i).nodup (ss i)
  obtain ⟨k,hk⟩ := interval_embedding _ simple (gap.trans (List.idxOf_le_length ..))
  obtain ⟨f,hf⟩ := exits _ _ xy.2.1
  refine ⟨k,fun s => ⟨f,fun d => ?_⟩⟩
  obtain ⟨idle,joint,g,hg⟩ := hf d
  obtain ⟨on,pos⟩ := hk s
  have lift {v w} : Before core i v w → Before rows i v w :=
    listBefore_of_sublist (ss _) (sub _)
  refine ⟨g,fun t => ?_⟩
  obtain ⟨step,c,hc⟩ := hg t
  refine ⟨c,fun m => ?_⟩
  obtain ⟨land,quiet,last⟩ := hc m
  refine ⟨xy.2.1,lift ⟨on,xy.2.1,by omega⟩,step,joint,last,land,idle,quiet,
    x,a,ret,nd,off,len,?_⟩
  by_cases eq : x = k s
  · exact .inl eq
  have := mt (List.idxOf_inj xy.1).mp eq
  exact .inr (lift ⟨xy.1,on,by omega⟩)

theorem count (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (core i).Sublist (rows i))
    (free : BridgeFree (Before rows) (h+5)) (exits : Exits rows core D L)
    (B : Finset (Fin p × Fin n)) (long : ∀ t ∈ B, Long core h L t.1 t.2) :
    B.card * L * D * L * D ≤ n*p := by
  choose k hk using fun t : B => records ss sub exits (long t t.property)
  choose f hf using fun t s => hk t s
  choose g hg using fun t s d => hf t s d
  choose c hc using fun t s d l => hg t s d l
  let key : (((↥B × Fin L) × Fin D) × Fin L) × Fin D → Fin n × Fin p :=
    fun ⟨⟨⟨⟨t,s⟩,d⟩,l⟩,m⟩ => (k t s,c t s d l m)
  have inj : Function.Injective key := by
    rintro ⟨⟨⟨⟨t,s⟩,d⟩,l⟩,m⟩ ⟨⟨⟨⟨v,r⟩,e⟩,q⟩,u⟩ eq
    obtain ⟨left,right⟩ : k t s = k v r ∧ c t s d l m = c v r e q u := Prod.mk.inj eq
    have mark := hc v r e q u
    rw [← left,← right] at mark
    obtain ⟨a,b,jj,zz⟩ := (hc t s d l m).unique ss sub free mark
    have same : t = v := Subtype.ext (Prod.ext a b)
    subst v
    have := (k t).injective left
    subst r
    have := (f t s).injective jj
    subst e
    have := (g t s d).injective zz
    subst q
    rw [(c t s d l).injective right]
  simpa using Fintype.card_le_of_injective key inj

end OnlineReachabilityPreservers.Detour.Citrine
