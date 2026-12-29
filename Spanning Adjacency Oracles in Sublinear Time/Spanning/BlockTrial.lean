import Mathlib.Data.Fintype.Prod
import Spanning.MatrixCount
import Spanning.Cuts

namespace Spanning.Lower
open Finset
variable {n b m p q k : ℕ} {X Y : Type}

abbrev Test (b m : ℕ) := Fin b × Fin m
abbrev ReaderTree (n q : ℕ) := Vertex n → Vertex n → Tree n Bool q

/-- A block trial consists of an ordinary input, a planted input for each
test, and a surrogate with one block removed or held fixed. The surrogate
depends only on outside data. Success is never required on the surrogate. -/
structure Trial (n b m : ℕ) (X Y : Type) where
  base : X → Input n
  plant : X → Test b m → Input n
  edge : X → Test b m → Vertex n × Vertex n
  distinct : ∀ x, Function.Injective (fun z => key (edge x z).1 (edge x z).2)
  cut : ∀ x z, ∃ f : Vertex n → Bool,
    cross (plant x z).graph f = {key (edge x z).1 (edge x z).2}
  owner : Vertex n → Fin b
  outside : X → Fin b → Y
  fixed : Fin b → Y → Input n
  localize : ∀ x (z : Test b m) (a : Probe n), (∀ v ∈ a.touches (base x), owner v ≠ z.1) →
    (plant x z).reply a = (base x).reply a ∧
    (fixed z.1 (outside x z.1)).reply a = (base x).reply a

namespace Trial
variable (D : Trial n b m X Y) (T : Program n p q)

def hits (x : X) : Finset (Test b m) :=
  (T.observed (D.base x)).image D.owner ×ˢ univ

theorem hit_budget (x : X) : (D.hits T x).card ≤ 2*p*m := by
  rw [hits,card_product,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (card_image_le.trans (T.observed_budget _))

def localReader (i : Fin b) (y : Y) : ReaderTree n q :=
  (T.run (D.fixed i y)).1

def ask (Q : Fin b → Y → ReaderTree n q) (x : X) (z : Test b m) (I : Input n) :=
  ((Q z.1 (D.outside x z.1) (D.edge x z).1 (D.edge x z).2).run I).1

theorem untouched (x : X) (z : Test b m) (h : z ∉ D.hits T x) :
    D.ask (D.localReader T) x z (D.base x) =
      respond (D.base x) T (D.edge x z).1 (D.edge x z).2 ∧
    D.ask (D.localReader T) x z (D.plant x z) =
      respond (D.plant x z) T (D.edge x z).1 (D.edge x z).2 := by
  have eq (a : Probe n) (s : a.touches (D.base x) ⊆ T.observed (D.base x)) :=
    D.localize x z a (fun v m e => h (mem_product.mpr
      ⟨mem_image.mpr ⟨v,s m,e⟩,mem_univ _⟩))
  have u := observed_run (D.base x) (D.plant x z) T (fun a s => (eq a s).1)
  have v := observed_run (D.base x) (D.fixed z.1 (D.outside x z.1)) T (fun a s => (eq a s).2)
  simp only [ask,localReader,respond,u,v,and_self]

def ordinary (Q : Fin b → Y → ReaderTree n q) (x : X) : Finset (Test b m) :=
  univ.filter fun z => D.ask Q x z (D.base x) = true

def planted (Q : Fin b → Y → ReaderTree n q) (x : X) : Finset (Test b m) :=
  univ.filter fun z => D.ask Q x z (D.plant x z) = true

theorem sparse (x : X) (h : Correct (D.base x) T k false) :
    (D.ordinary (D.localReader T) x).card ≤ k+2*p*m := by
  obtain ⟨H,_,size,answers⟩ := h
  let A := D.ordinary (D.localReader T) x
  let U := D.hits T x
  have a : (A \ U).card ≤ H.card := by
    apply card_le_card_of_injOn (fun z => key (D.edge x z).1 (D.edge x z).2)
    · intro z hz
      obtain ⟨r,u⟩ := mem_sdiff.mp hz
      have yes := (mem_filter.mp r).2
      rw [(D.untouched T x z u).1] at yes
      exact (answers _ _ (by simp)).mp yes
    · exact (D.distinct x).injOn
  have sub : A ⊆ (A \ U) ∪ U := by
    intro z m
    by_cases g : z ∈ U
    · exact mem_union_right _ g
    · exact mem_union_left _ (mem_sdiff.mpr ⟨m,g⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (a.trans size) (D.hit_budget T x)))

theorem forced (x : X) (z : Test b m) (h : Correct (D.plant x z) T k false) :
    z ∈ D.planted (D.localReader T) x ∪ D.hits T x := by
  by_cases u : z ∈ D.hits T x
  · exact mem_union_right _ u
  obtain ⟨f,c⟩ := D.cut x z
  obtain ⟨H,span,_,ans⟩ := h
  apply mem_union_left
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [(D.untouched T x z u).2]
  exact (ans _ _ (by simp)).mpr (bridge_required span c)

end Trial
end Spanning.Lower
