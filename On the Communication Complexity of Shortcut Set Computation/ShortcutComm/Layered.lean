import ShortcutComm.Paraboloid
import ShortcutComm.IndexSequence

/-! Acyclicity, infinite bridge girth and size of the layered path system. -/
namespace ShortcutComm.Grid
open Paths Finset
noncomputable section

variable {d L r n : ℕ} {a b : Id d L r} {x y : Fin n}
namespace Layout
variable (g : Layout d L r n)

def route (a : Id d L r) := seq (g.place a) L

def paths : Family (Fin n) := univ.image g.route

theorem inside (a : Id d L r) : g.route a ∈ g.paths :=
  mem_image.mpr ⟨a,mem_univ _,rfl⟩

theorem simple (a : Id d L r) : (g.route a).Nodup := by
  apply seq_simple
  intro i hi j hj e
  have h := congrArg g.read e
  rw [g.good _ _ hi,g.good _ _ hj] at h
  exact layer_eq h

theorem location (h : x ∈ g.route a) : ∃ i ≤ L, g.read x = line a i := by
  obtain ⟨i,hi,rfl⟩ := seq_mem.mp h
  exact ⟨i,hi,g.good a i hi⟩

theorem step (h : pathEdges (g.route a) x y) :
    ∃ i < L, g.read x = line a i ∧ g.read y = line a (i+1) := by
  obtain ⟨i,hi,rfl,rfl⟩ := seq_step h
  exact ⟨i,hi,g.good _ _ hi.le,g.good _ _ hi⟩

theorem rises (e : graph g.paths x y) : (g.read x).1 < (g.read y).1 := by
  obtain ⟨p,hp,he⟩ := graph_iff.mp e
  obtain ⟨b,_,rfl⟩ := mem_image.mp hp
  obtain ⟨i,_,hx,hy⟩ := g.step he
  rw [hx,hy]; exact Nat.lt_succ_self _

theorem monotone {V : Type} {G : Graph V} {s t : V} {α : Type} [Preorder α]
    (f : V → α) (h : ∀ i j, G i j → f i ≤ f j) (w : Reach G s t) : f s ≤ f t := by
  obtain ⟨_,w⟩ := w
  induction w with
  | nil => exact le_rfl
  | cons e _ ih => exact le_trans (h _ _ e) ih

theorem acyclic : DAG (graph g.paths) := by
  intro u v e w
  exact Nat.not_le_of_lt (g.rises e)
    (monotone (fun a => (g.read a).1) (fun _ _ f => (g.rises f).le) w)

theorem supports (a : Id d L r) (w : Reach (graph g.paths) x y) :
    height a.2 (g.read x) ≤ height a.2 (g.read y) := by
  apply monotone (fun v => height a.2 (g.read v)) _ w
  intro u v e
  obtain ⟨p,hp,he⟩ := graph_iff.mp e
  obtain ⟨b,_,rfl⟩ := mem_image.mp hp
  obtain ⟨i,_,hx,hy⟩ := g.step he
  rw [hx,hy,line_step]; exact le_add_of_nonneg_right (delta_nn _ _)

theorem constant (h : x ∈ g.route a) :
    height a.2 (g.read x) = height a.2 (line a 0) := by
  obtain ⟨i,_,hx⟩ := g.location h
  rw [hx,line_constant]

theorem strict (h : x ∈ g.route a) (he : pathEdges (g.route b) x y)
    (hn : a ≠ b) : height a.2 (g.read x) < height a.2 (g.read y) := by
  obtain ⟨i,_,hi⟩ := g.location h
  obtain ⟨j,_,hx,hy⟩ := g.step he
  rw [hx,hy]
  exact different a b (hi.symm.trans hx) hn

theorem injective (hl : 1 ≤ L) : Function.Injective g.route := by
  intro a b e
  by_contra hn
  have he : pathEdges (g.route b) (g.place b 0) (g.place b 1) := seq_first _ hl
  obtain ⟨h1,h2⟩ := endpoints he
  rw [←e] at h1 h2
  have ha := g.strict h1 he hn
  rw [g.constant h1,g.constant h2] at ha
  exact lt_irrefl _ ha

theorem noDetour : NoDetour g.paths := by
  intro p hp u hu v hv w
  obtain ⟨a,_,rfl⟩ := mem_image.mp hp
  obtain ⟨_,w⟩ := w
  cases w with
  | nil => rfl
  | @cons _ z _ _ e t =>
    obtain ⟨q,hq,hq'⟩ := graph_iff.mp e
    obtain ⟨hn,hm⟩ := mem_erase.mp hq
    obtain ⟨b,_,rfl⟩ := mem_image.mp hm
    have hd : a ≠ b := fun h => hn (congrArg g.route h.symm)
    have h1 := g.strict hu hq' hd
    have h2 := g.supports a (t.reach.mono (graph_mono (erase_subset _ _)))
    have ht := lt_of_lt_of_le h1 h2
    rw [g.constant hu,g.constant hv] at ht
    exact False.elim (lt_irrefl _ ht)

theorem system : System g.paths := by
  refine ⟨g.acyclic,?_,?_,g.noDetour.free⟩
  · intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact g.simple a
  · intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact seq_ne_nil _ _

theorem count (hl : 1 ≤ L) : g.paths.card = (L*r^2)^(d+1) := by
  rw [paths,card_image_of_injective _ (g.injective hl),card_univ,path_count]

theorem size (hl : 1 ≤ L) : total g.paths = (L*r^2)^(d+1) * (L+1) := by
  have hp : ∀ p ∈ g.paths, p.length = L+1 := by
    intro p h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact seq_length _ _
  rw [total,sum_const_nat hp,g.count hl]

end Layout
end
end ShortcutComm.Grid
