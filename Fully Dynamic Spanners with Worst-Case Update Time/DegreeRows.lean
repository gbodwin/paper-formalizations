import DynamicSpanners.Refresh
namespace DynamicSpanners.Density
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def cut (k : ℕ) (G : Graph V) := rows fun u => first k (out G u)
def extra (k : ℕ) (G : Graph V) := G \ cut k G
def rev (G : Graph V) := G.image Prod.swap
def reserve (k : ℕ) (G : Graph V) := cut k G ∪ cut k (rev (extra k G))

omit [Fintype V] in
@[simp] theorem rev_eq {G : Graph V} {u v : V} : (u,v) ∈ rev G ↔ (v,u) ∈ G := by
  simp [rev]

@[simp] theorem cut_eq {k : ℕ} {G : Graph V} {u v : V} :
    (u,v) ∈ cut k G ↔ v ∈ first k (out G u) := mem_rows

@[simp] theorem extra_eq {k : ℕ} {G : Graph V} {u v : V} :
    (u,v) ∈ extra k G ↔ v ∈ out G u \ first k (out G u) := by simp [extra,out]

theorem included (k : ℕ) (G : Graph V) : cut k G ⊆ G := by
  rintro ⟨u,v⟩ h
  exact (mem_filter.mp (first_sub _ _ (cut_eq.mp h))).2

theorem cut_degree (k : ℕ) (G : Graph V) : Degree (cut k G) k := by
  intro u
  have e : out (cut k G) u = first k (out G u) := by ext; simp [out]
  rw [e,first_size];exact min_le_left ..

theorem unpaid {k : ℕ} {G : Graph V} {u v : V} (h : (u,v) ∈ extra k G) :
    k < (out G u).card := by
  by_contra! s
  have a := extra_eq.mp h
  rw [first_all s] at a
  simp at a

omit [Fintype V] in
theorem row_drop {s t : Finset V} (sub : s ⊆ t) (k : ℕ) :
    s \ first k s ⊆ t \ first k t ∧
    ((t \ first k t) \ (s \ first k s)).card ≤ (t \ s).card := by
  have a : s \ first k s ⊆ t \ first k t := by
    intro x h
    obtain ⟨m,n⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨sub m,fun z =>
      (mem_sdiff.mp (first_new sub k (mem_sdiff.mpr ⟨z,n⟩))).2 m⟩
  refine ⟨a,?_⟩
  rw [card_sdiff_of_subset a,card_sdiff_of_subset sub,card_sdiff_of_subset (first_sub ..),
    card_sdiff_of_subset (first_sub ..),first_size,first_size]
  omega

omit [Fintype V] in
theorem one_row {A B : Graph V} (u : V) (r : Finset V)
    (atTail : ∀ x y, (x,y) ∈ A \ B → x=u)
    (atRow : ∀ y, (u,y) ∈ A \ B → y ∈ r) (b : r.card ≤ 1) :
    (A \ B).card ≤ 1 := by
  have sub : A \ B ⊆ r.image (u,·) := by
    rintro ⟨x,y⟩ m
    obtain rfl := atTail x y m
    exact mem_image.mpr ⟨y,atRow y m,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans b)

theorem insert_bounds (G : Graph V) (k : ℕ) (u v : V) :
    let H := insert (u,v) G
    edits (cut k G) (cut k H) ≤ 2 ∧ extra k G ⊆ extra k H ∧
      (extra k H \ extra k G).card ≤ 1 := by
  intro H
  have eq (x : V) (ne : x≠u) : out H x = out G x := by ext; simp [H,out,ne]
  have s (x : V) : out G x ⊆ out H x := fun _ m =>
    mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem (mem_filter.mp m).2⟩
  have z : out H u \ out G u ⊆ {v} := by intro y;simp [H,out];grind
  have b := (card_le_card z).trans (card_singleton _).le
  have f := first_delta (s u) k
  refine ⟨Nat.add_le_add (one_row u _ ?_ ?_ (f.2.trans b)) (one_row u _ ?_ ?_ (f.1.trans b)),
    ?_,one_row u _ ?_ ?_ ((row_drop (s u) k).2.trans b)⟩
  · intro x y m;by_contra h;simp [eq x h] at m
  · intro y; simp
  · intro x y m;by_contra h;simp [eq x h] at m
  · intro y; simp
  · rintro ⟨x,y⟩ m
    exact extra_eq.mpr ((row_drop (s x) k).1 (extra_eq.mp m))
  · intro x y m;by_contra h;simp [eq x h] at m;grind
  · intro y; simp
end DynamicSpanners.Density
