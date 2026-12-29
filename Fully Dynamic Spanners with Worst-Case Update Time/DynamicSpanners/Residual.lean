import DynamicSpanners.Prefix

namespace DynamicSpanners
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def nbr (G : Graph V) (u : V) := univ.filter fun v => (u,v) ∈ G ∨ (v,u) ∈ G

@[simp] theorem mem_nbr {G : Graph V} {u v : V} : v ∈ nbr G u ↔ Adj G u v := by
  simp [nbr, Adj]

def rows (f : V → Finset V) : Graph V := univ.biUnion fun u => (f u).image (u, ·)

@[simp] theorem mem_rows {f : V → Finset V} {u v : V} : (u,v) ∈ rows f ↔ v ∈ f u := by
  simp [rows]

def out (G : Graph V) (u : V) := univ.filter fun v => (u,v) ∈ G
def Degree (G : Graph V) (d : ℕ) := ∀ u, (out G u).card ≤ d

theorem rows_size {f : V → Finset V} {d : ℕ} (h : ∀ u, (f u).card ≤ d) :
    (rows f).card ≤ Fintype.card V * d :=
  unionBound _ _ _ fun i _ => card_image_le.trans (h i)

def B (d : ℕ) (G : Graph V) := rows fun u => first d (nbr G u)

theorem B_sub (d : ℕ) (G : Graph V) : Sub (B d G) G := by
  have h : ∀ x y, (x,y) ∈ B d G → Adj G x y :=
    fun x _ a => mem_nbr.mp (first_sub d (nbr G x) (mem_rows.mp a))
  intro u v e
  exact e.elim (h u v) fun a => (h v u a).rev

theorem B_degree (d : ℕ) (G : Graph V) : Degree (B d G) d := by
  intro u
  have eq : out (B d G) u = first d (nbr G u) := by ext; simp [out, B]
  rw [eq, first_size]; exact min_le_left ..

theorem B_size (d : ℕ) (G : Graph V) : (B d G).card ≤ Fintype.card V * d :=
  rows_size fun u => by rw [first_size]; exact min_le_left ..

theorem omitted {G : Graph V} {u v : V} {d : ℕ} (e : Adj G u v)
    (h : ¬Adj (B d G) u v) : d < (nbr G u).card := by
  apply lt_of_not_ge
  intro le
  apply h
  left
  unfold B
  rw [mem_rows, first_all le]; exact mem_nbr.mpr e

theorem row_changes {f g : V → Finset V} (u v : V)
    (same : ∀ x, x ≠ u → x ≠ v → f x = g x)
    (small : ∀ x, (f x \ g x).card ≤ 1) : (rows f \ rows g).card ≤ 2 := by
  let diff := fun x => ((f x \ g x).image (x, ·))
  have sub : rows f \ rows g ⊆ ({u,v} : Finset V).biUnion diff := by
    rintro ⟨x,y⟩ h
    simp only [mem_sdiff, mem_rows] at h
    have hx : x ∈ ({u,v} : Finset V) := by
      by_contra hn
      simp at hn
      exact h.2 (same x hn.1 hn.2 ▸ h.1)
    exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,mem_sdiff.mpr h,rfl⟩⟩
  refine (card_le_card sub).trans ((unionBound _ diff 1 fun i _ =>
    card_image_le.trans (small i)).trans ?_)
  rw [Nat.mul_one]
  exact (card_insert_le ..).trans (by simp)

theorem B_insert (G : Graph V) (d : ℕ) (u v : V) :
    (B d (insert (u,v) G) \ B d G).card ≤ 2 ∧
    (B d G \ B d (insert (u,v) G)).card ≤ 2 := by
  have same : ∀ x, x ≠ u → x ≠ v → nbr (insert (u,v) G) x = nbr G x := by
    intro x h k
    ext y
    simp [nbr, h, k]
  have change (x : V) :
      (first d (nbr (insert (u,v) G) x) \ first d (nbr G x)).card ≤ 1 ∧
      (first d (nbr G x) \ first d (nbr (insert (u,v) G) x)).card ≤ 1 := by
    have inc : nbr G x ⊆ nbr (insert (u,v) G) x := by
      intro y h
      exact mem_nbr.mpr (Sub.of_subset (subset_insert _ _) (mem_nbr.mp h))
    have small : nbr (insert (u,v) G) x \ nbr G x ⊆ {if x = u then v else u} := by
      intro y
      simp only [nbr, mem_sdiff, mem_filter, mem_univ, true_and, mem_insert,
        Prod.mk.injEq, mem_singleton]
      split <;> grind
    have bound := (card_le_card small).trans (le_of_eq (card_singleton _))
    exact ⟨(first_delta inc d).1.trans bound, (first_delta inc d).2.trans bound⟩
  exact ⟨row_changes u v (fun x h k => congrArg _ (same x h k)) fun x => (change x).1,
    row_changes u v (fun x h k => congrArg _ (same x h k).symm) fun x => (change x).2⟩

end DynamicSpanners
