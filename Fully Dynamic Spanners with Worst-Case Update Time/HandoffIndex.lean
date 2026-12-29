import HandoffScript
namespace DynamicSpanners.Regroup.Link
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Color records of a single incidence. The implementation can keep the inverse
slot pointer. The finite definition also works between the two endpoint edits. -/
def colors (S : Finset V) (g : Scene V) (e : Edge V) :=
  (range (Fintype.card V+1)).biUnion fun j =>
    let X := g.cells e.1 j
    if e.2 ∈ X then lamp S X else ∅

def keys (S : Finset V) (g : Scene V) (e : Edge V) :=
  if e ∈ g.graph then colors S g e ×ˢ colors S g e.swap else ∅

theorem colors_mem (S : Finset V) (g : Scene V) (e : Edge V) (c : V) :
    c ∈ colors S g e ↔ label (collect g) S e.1 e.2 c := by
  constructor
  · intro h
    obtain ⟨j,m,p⟩ := mem_biUnion.mp h
    dsimp only at p
    split at p
    next n =>
      exact ⟨_,mem_image.mpr ⟨(e.1,j),mem_product.mpr ⟨mem_univ _,m⟩,rfl⟩,n,p⟩
    next => simp at p
  · rintro ⟨X,m,h,p⟩
    obtain ⟨⟨v,j⟩,b,z⟩ := mem_image.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
    refine mem_biUnion.mpr ⟨j,(mem_product.mp b).2,?_⟩
    dsimp only [row] at h p ⊢
    simp only [h,ite_true]
    exact p

theorem keys_mem (S : Finset V) (s : Bank V) (K : ℕ) (e p : Edge V) :
    p ∈ keys S (s.view K) e ↔ e ∈ bucket s.graph (s.book K) S p := by
  have eq (u v c : V) : label (collect (s.view K)) S u v c ↔ label (s.book K) S u v c := by
    exact ⟨fun ⟨X,m,h,t⟩ => ⟨X,(bank_rows s K u ⟨v,h⟩).mp m,h,t⟩,
      fun ⟨X,m,h,t⟩ => ⟨X,(bank_rows s K u ⟨v,h⟩).mpr m,h,t⟩⟩
  unfold keys bucket
  rw [mem_filter]
  split <;> simp_all [colors_mem,show (s.view K).graph = s.graph from rfl]

def scan (S : Finset V) (g : Scene V) : Op V → List (Edge V)
  | .cell u (j,x) =>
    if x ∈ S then (insert x (g.cells u j)).sort.map (u, ·) else []
  | _ => []

omit [Fintype V] in
theorem unchanged (S X : Finset V) (x y : V) (n : y ≠ x)
    (outside : x ∈ S → y ∉ insert x X) :
    (if y ∈ X then lamp S X else ∅) =
    (if y ∈ flip X x then lamp S (flip X x) else ∅) := by
  have a : y ∈ flip X x ↔ y ∈ X := by simp [flip_mem,n]
  by_cases b : y ∈ X
  · have no : x ∉ S := fun h => outside h (mem_insert_of_mem b)
    have eq : X ∩ S = flip X x ∩ S := by ext; simp only [mem_inter,flip_mem];grind
    simp [a,b,lamp,eq]
  · simp [a,b]

theorem unscanned (S : Finset V) (g : Scene V) (z : Op V) (e : Edge V)
    (n : e ∉ z.tag :: scan S g z) : colors S g e = colors S (act g z) e := by
  cases z with
  | arc | idle => rfl
  | cell u p =>
    obtain ⟨j,x⟩ := p
    obtain ⟨v,y⟩ := e
    by_cases b : v=u
    · subst v
      have ne : y ≠ x := by intro h;subst y;exact n (List.mem_cons_self ..)
      have outside (m : x ∈ S) : y ∉ insert x (g.cells u j) := by
        intro c
        apply n
        apply List.mem_cons_of_mem
        simpa [scan,m] using c
      unfold colors
      apply biUnion_congr rfl
      intro i _
      by_cases a : i=j
      · subst i;simpa [act,run] using unchanged S (g.cells u j) x y ne outside
      · simp [act,run,a]
    · simp [colors,act,b]

theorem stable_key (S : Finset V) (g : Scene V) (z : Op V) (e : Edge V)
    (a : e ∉ z.tag :: scan S g z) (b : e.swap ∉ z.tag :: scan S g z) :
    keys S g e = keys S (act g z) e := by
  have same : e ∈ (act g z).graph ↔ e ∈ g.graph := by
    cases z with
    | arc p =>
      have n : e ≠ p := fun h => a (List.mem_cons.mpr (.inl h))
      simp [act,flip_mem,n]
    | idle | cell => rfl
  simp only [keys,same,unscanned S g z e a,unscanned S g z e.swap b]
end DynamicSpanners.Regroup.Link
