import HandoffPool
namespace DynamicSpanners.Regroup.Link
open Finset
variable {V : Type*} [LinearOrder V]
abbrev Edge (V : Type*) := V × V
def diff (G H : Graph V) := (G \ H) ∪ (H \ G)
def ordered (G : Graph V) := (G.image (toLex : V × V → V ×ₗ V)).sort.map ofLex

theorem ordered_ok (G : Graph V) :
    (ordered G).Nodup ∧ (ordered G).toFinset = G ∧ (ordered G).length = G.card := by
  have nd : (ordered G).Nodup := List.Nodup.map (fun _ _ h => congrArg toLex h)
    (sort_nodup _ _)
  have eq : (ordered G).toFinset = G := by ext ⟨u,v⟩; simp [ordered]
  exact ⟨nd,eq,(List.toFinset_card_of_nodup nd).symm.trans (congrArg Finset.card eq)⟩

theorem flipped (G H : Graph V) : (ordered (diff G H)).foldl flip G = H := by
  have aux (es : List (Edge V)) (nd : es.Nodup) (a : Edge V) (X : Graph V) :
      a ∈ es.foldl flip X ↔ if a ∈ es then a ∉ X else a ∈ X := by
    induction es generalizing X with
    | nil => simp
    | cons e es ih =>
      obtain ⟨n,b⟩ := List.nodup_cons.mp nd
      rw [List.foldl_cons,ih b,flip_mem]
      by_cases eq : a=e
      · subst a;simp [n]
      · simp [eq]
  ext a
  obtain ⟨nd,h,_⟩ := ordered_ok (diff G H)
  rw [aux _ nd]
  have z : a ∈ ordered (diff G H) ↔ a ∈ diff G H := by rw [← List.mem_toFinset,h]
  simp only [z]
  simp only [diff,mem_union,mem_sdiff]
  split <;> tauto

/-- A candidate set produced from changed local prefixes. The master can
screen these keys by comparing their old and new aggregate presence. -/
def changes (d : ℕ) (g : Scene V) : Op V → Graph V
  | .cell u p =>
    let X := g.cells u p.1
    diff (addr u (first d X)) (addr u (first d (flip X p.2)))
  | _ => ∅

def candidates (d : ℕ) (g : Scene V) : List (Op V) → Graph V
  | [] => ∅
  | z::zs => changes d g z ∪ candidates d (act g z) zs

theorem few (d : ℕ) (g : Scene V) (zs : List (Op V)) :
    (candidates d g zs).card ≤ 2*zs.length := by
  induction zs generalizing g with
  | nil => simp [candidates]
  | cons z zs ih =>
    rw [candidates,List.length_cons,Nat.mul_succ,Nat.add_comm]
    apply (card_union_le ..).trans
    apply Nat.add_le_add _ (ih _)
    cases z with
    | cell u p => exact (card_union_le ..).trans (flip_prefix ..)
    | arc | idle => simp [changes]

variable [Fintype V]
theorem screen (d : ℕ) (g : Scene V) (zs : List (Op V)) :
    diff (residual d (collect g)) (residual d (collect (zs.foldl act g))) ⊆ candidates d g zs := by
  induction zs generalizing g with
  | nil => simp [diff]
  | cons z zs ih =>
    have e : diff (residual d (collect g)) (residual d (collect (act g z))) ⊆ changes d g z := by
      cases z with
      | cell u p =>
        have a := only d _ _ _ (row_same g u p)
        have b := only d _ _ (u,p.1) (fun a h => (row_same g u p a h).symm)
        simpa [row,act,run,changes,diff] using union_subset_union a b
      | arc e =>
        change diff (residual d (collect g)) (residual d (collect g)) ⊆ _
        simp [diff]
      | idle e => simp [act,diff]
    rw [candidates,List.foldl_cons]
    apply Subset.trans _ (union_subset_union e (ih (act g z)))
    intro y
    simp only [diff,mem_union,mem_sdiff]
    tauto

def plan (K d : ℕ) (s : Bank V) (e : Edge V) :=
  let z := edit K s e
  let R := residual d (s.book K)
  let T := residual d (z.1.book K)
  ordered ((candidates d (s.view K) z.2).filter (fun a => a ∈ diff R T))

theorem plan_ok {K : ℕ} (d : ℕ) (hp : 0<K) {s : Bank V} (ok : s.ok) (e : Edge V) :
    let z := edit K s e
    let es := plan K d s e
    es.length ≤ 12 ∧ es.foldl flip (residual d (s.book K)) = residual d (z.1.book K) ∧
    (candidates d (s.view K) z.2).card ≤ 14 := by
  intro z es
  obtain ⟨_,_,l,_,eq⟩ := edit_ok hp ok e
  have a := screen d (s.view K) z.2
  rw [show z.2.foldl act (s.view K) = z.1.view K from eq,rem_eq,rem_eq] at a
  have exactKeys : es = ordered (diff (residual d (s.book K)) (residual d (z.1.book K))) := by
    unfold es plan
    apply congrArg ordered
    ext y
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨a h,h⟩⟩
  rw [exactKeys,(ordered_ok _).2.2]
  refine ⟨(card_union_le ..).trans (rem_diff K d s e hp ok),flipped ..,?_⟩
  exact (few ..).trans (Nat.mul_le_mul_left 2 l)

def route (K : ℕ) (s : Bank V) : List (Edge V) → Bank V × List (Op V)
  | [] => (s,[])
  | e::es =>
    let z := edit K s e
    let t := route K z.1 es
    (t.1,z.2 ++ t.2)

theorem route_ok {K : ℕ} (hp : 0<K) {s : Bank V} (ok : s.ok) (es : List (Edge V)) :
    let z := route K s es
    z.1.graph = es.foldl flip s.graph ∧ z.1.ok ∧ z.2.length ≤ 7*es.length ∧
    Trace K (s.view K) z.2 ∧ z.2.foldl act (s.view K) = z.1.view K := by
  induction es generalizing s with
  | nil => exact ⟨rfl,ok,le_rfl,trivial,rfl⟩
  | cons e es ih =>
    obtain ⟨x,o,l,t,v⟩ := edit_ok hp ok e
    obtain ⟨x',o',l',t',v'⟩ := ih o
    dsimp only [route]
    rw [List.length_append,List.length_cons,trace_cat,List.foldl_append,List.foldl_cons,v]
    refine ⟨x'.trans (congrArg (es.foldl flip) x),o',?_,⟨t,t'⟩,v'⟩
    rw [Nat.mul_succ];omega
end DynamicSpanners.Regroup.Link
