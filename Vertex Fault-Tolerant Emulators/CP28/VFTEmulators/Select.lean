import VFTEmulators.Barrier
namespace VFTEmulators.Inter
open Finset Live
open scoped Classical
noncomputable section
variable {V B : Type} {S : Graph V} {k : ℕ}
  (D : View B S k) {u j : ℕ} {p l r : Word B} {e : Sym2 B} {a : Tag S k}

variable [DecidableEq V] [DecidableEq B] [Fintype V] {f R L : ℕ}
def targets (f R L : ℕ) :=
  (D.G ×ˢ (univ : Finset (V × V))).filter fun z =>
    ∃ u T, Later D f R L z.1 z.2 u T

abbrev pathType (B : Type) := ℕ × Word B
def tagSet (p : pathType B) := marks D p.1 p.2

omit [Fintype V] in
theorem push {T : Finset (Word B)}
    (cap : Record.Spread (Record.cost f R L) (8*k) T (marks D u)) :
    Record.Spread (Record.cost f R L) (8*k) (T.image (Prod.mk u)) (tagSet D) := by
  intro z hz s sub
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  rw [card_image_of_injective _ (fun _ _ eq => (Prod.mk.inj eq).2)]
  refine (Nat.mul_le_mul_left _ ?_).trans (cap p hp s sub)
  rw [filter_image]
  exact card_image_le

def Captured (C : Length.Code V) (a : Sym2 B) (uv : V × V) :=
  ∃ u p, Base D u p ∧ 2 ≤ p.length ∧ endsAt D.G D.π p uv ∧
    (∀ x ∈ p, projectEdge D.π x ∈ C.1) ∧
    ∃ e, Top D p e ∧ D.rank a < D.rank e ∧ (projectEdge D.π e,D.F e) ∈ C.2

omit [Fintype V] in
theorem capture {C : Length.Code V} {a : Sym2 B} {uv : V × V} {W : Sym2 V → Finset V}
    (eq : ∀ x ∈ D.G, D.F x = W (projectEdge D.π x))
    (h : Base D u p) (big : 2 ≤ p.length) (ep : endsAt D.G D.π p uv)
    (later : ∃ e, Top D p e ∧ D.rank a < D.rank e)
    (keep : ∀ x ∈ marks D u p, Record.edgeOf x ∈ C.1 ∧
      (x.2.2 → (Record.edgeOf x,W (Record.edgeOf x)) ∈ C.2)) :
    Captured D C a uv := by
  refine ⟨u,p,h,big,ep,?_,?_⟩
  · intro x hx
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
    obtain ⟨z,m,_,e⟩ := labelAt D h
    rw [← e]
    exact (keep z m).1
  obtain ⟨e,t,lt⟩ := later
  obtain ⟨l,r,rfl⟩ := List.append_of_mem t.1
  obtain ⟨z,m,i,g⟩ := labelAt D h
  have hi : z.2.2 := by
    obtain ⟨_,_,_,_,_,_,_,hz⟩ := occurrence D m
    rw [hz,i,role]
    exact decide_eq_true (peak D h t big)
  refine ⟨e,t,lt,?_⟩
  rw [eq _ ((info D h).2.2.1 e t.1),← g]
  exact (keep z m).2 hi

theorem select (W : Sym2 V → Finset V)
    (eq : ∀ x ∈ D.G, D.F x = W (projectEdge D.π x))
    (sm : ∀ e ∈ S, (W e).card ≤ f)
    (hk : 0 < k) (hr : 0 < R) (hl : 0 < L) (hf : 0 < f)
    (room : D.G.card*(Fintype.card V*Fintype.card V) < 2^R) :
    ∃ C ∈ Record.book V f k L S.card, C.1 ⊆ S ∧
      (∀ e U, (e,U) ∈ C.2 → e ∈ S ∧ U = W e) ∧
      ∀ a ∈ D.G, ∀ uv u T, Later D f R L a uv u T → Captured D C a uv := by
  let E := targets D f R L
  have ex : ∀ z ∈ E, ∃ u T, Later D f R L z.1 z.2 u T := fun _ h => (mem_filter.mp h).2
  choose! offset paths valid using ex
  let sets := fun z => (paths z).image (Prod.mk (offset z))
  have pos (z) (m : z ∈ E) : (sets z).Nonempty := (valid z m).1.image _
  have cap (z) (m : z ∈ E) := push D (valid z m).2.1
  have sz : E.card < 2^R := (card_filter_le ..).trans_lt (by
    rw [card_product,card_univ,Fintype.card_prod];exact room)
  obtain ⟨C,mc,sub,ac,cover⟩ := Record.compress W sm hk hr hl hf E sets (tagSet D)
    pos cap (fun _ _ _ _ => markSize D _ _) sz
  refine ⟨C,mc,sub,ac,?_⟩
  intro a ma uv u T lat
  have m : (a,uv) ∈ E := mem_filter.mpr ⟨mem_product.mpr ⟨ma,mem_univ _⟩,u,T,lat⟩
  obtain ⟨p,hp,all⟩ := cover (a,uv) m
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
  obtain ⟨seg,big,ep,later⟩ := (valid _ m).2.2 w hw
  exact capture D eq seg big ep later all
end
end VFTEmulators.Inter
