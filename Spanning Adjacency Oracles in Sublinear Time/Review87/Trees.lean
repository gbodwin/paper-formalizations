import Spanning.Lower
import Spanning.Breadth
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! PDF p. 14, no-promise tree illustration. All labeled trees with one fixed
arbitrary row order per tree. A successful all-pairs zero-probe decoder
determines the tree. We count outputs, which can only improve the bound
obtained by counting padded transcripts. -/
namespace Spanning.Review87.Trees
open Finset Lower Breadth
variable {n p s : ℕ}

def TreeGraph (G : Graph (Vertex n)) : Prop :=
  Simple G ∧ IsForest G ∧ ∀ v w, Reach G v w

open Classical in
noncomputable def trees (n : ℕ) : Finset (Graph (Vertex n)) :=
  univ.powerset.filter TreeGraph

theorem mem_trees (G : Graph (Vertex n)) : G ∈ trees n ↔ TreeGraph G := by
  classical
  simp [trees]

noncomputable def rowOrder (G : Graph (Vertex n)) (h : Simple G) : Input n where
  graph := G
  simple := h
  neighbors v := (univ.filter (fun w => key v w ∈ G)).toList
  unique _ := nodup_toList _
  exactList _ _ := by simp

def parent (sp : 0 < s) (sn : s ≤ n) (f : Fin s → Fin s) (v : Vertex n) : Vertex n :=
  if a : s ≤ v.val ∧ v.val-s < s then
    ⟨(f ⟨v.val-s,a.2⟩).val,lt_of_lt_of_le (Fin.isLt _) sn⟩
  else ⟨0,by omega⟩

variable (sp : 0 < s) (sn : s ≤ n)
theorem small (f : Fin s → Fin s) (v : Vertex n) :
    (parent sp sn f v).val < s := by
  unfold parent
  split
  · rename_i a
    exact (f ⟨v.val-s,a.2⟩).isLt
  · exact sp

theorem low (f : Fin s → Fin s) (v : Vertex n) (h : v.val < s) :
    (parent sp sn f v).val = 0 := by
  simp [parent,not_le.mpr h]

def planted (f : Fin s → Fin s) : Graph (Vertex n) :=
  univ.filter fun e => 0 < e.2.val ∧ e.1 = parent sp sn f e.2

theorem spec (f : Fin s → Fin s) (u v : Vertex n) :
    (u,v) ∈ planted sp sn f ↔ 0 < v.val ∧ u = parent sp sn f v := by
  simp [planted]

theorem planted_tree (f : Fin s → Fin s) : planted sp sn f ∈ trees n := by
  let z : Vertex n := ⟨0,by omega⟩
  let P := parent sp sn f
  have flat (v : Vertex n) : P (P v) = z := Fin.ext (low sp sn f _ (small sp sn f v))
  have down (v : Vertex n) (hv : 0 < v.val) : P v < v := by
    change (parent sp sn f v).val < v.val
    by_cases h : v.val < s
    · rwa [low sp sn f v h]
    · exact lt_of_lt_of_le (small sp sn f v) (le_of_not_gt h)
  have link (v : Vertex n) : Reach (planted sp sn f) (P v) v := by
    by_cases hv : 0 < v.val
    · exact .edge ((spec sp sn f _ _).mpr ⟨hv,rfl⟩)
    · have a := low sp sn f v (by omega)
      have b : P v = v := Fin.ext (a.trans (by omega))
      rw [b]
      exact .refl _ _
  have connected (v : Vertex n) : Reach (planted sp sn f) z v := by
    rw [← flat v]
    exact (link _).trans (link _)
  apply (mem_trees _).mpr
  refine ⟨?_,?_,fun v w => (connected v).symm.trans (connected w)⟩
  · rintro ⟨u,v⟩ h
    obtain ⟨hv,rfl⟩ := (spec sp sn f u v).mp h
    exact down v hv
  · rintro ⟨u,v⟩ h
    obtain ⟨hv,rfl⟩ := (spec sp sn f u v).mp h
    have zv : z ≠ v := fun a => (ne_of_lt hv) (congrArg Fin.val a)
    have pv := ne_of_lt (down v hv)
    refine ⟨fun w => decide (w = v ∨ P w = v),?_,?_⟩
    · change decide (P v = v ∨ P (P v) = v) ≠ decide (v = v ∨ P v = v)
      simp [pv,flat,zv]
    · rintro ⟨a,w⟩ g diff
      obtain ⟨_,rfl⟩ := (spec sp sn f a w).mp g
      have wv : w ≠ v := by rintro rfl; exact diff rfl
      change decide (P w = v ∨ P (P w) = v) = decide (w = v ∨ P w = v)
      simp [flat,zv,wv]

include sp sn in
theorem many (wide : s+s ≤ n) : s^s ≤ (trees n).card := by
  classical
  have h : Function.Injective (planted sp sn) := by
    intro f g eq
    funext i
    let v : Vertex n := ⟨s+i.val,by omega⟩
    have hv : 0 < v.val := by dsimp [v]; omega
    have a := (spec sp sn f (parent sp sn f v) v).mpr ⟨hv,rfl⟩
    rw [eq] at a
    have b := congrArg Fin.val ((spec sp sn g _ _).mp a).2
    apply Fin.ext
    simpa [parent,v] using b
  have sub : univ.image (planted sp sn) ⊆ trees n := by
    intro G hG
    obtain ⟨f,_,rfl⟩ := mem_image.mp hG
    exact planted_tree sp sn f
  simpa [card_image_of_injective _ h, Fintype.card_fun] using card_le_card sub

theorem reply_le (I : Input n) (a : Probe n) : I.reply a ≤ n := by
  cases a with
  | degree u =>
    have h := card_le_univ (I.neighbors u).toFinset
    rw [List.toFinset_card_of_nodup (I.unique u),Fintype.card_fin] at h
    exact h
  | matrix u v =>
    change (I.adj u v).toNat ≤ n
    have pos : 0 < n := Nat.zero_lt_of_lt u.isLt
    cases I.adj u v <;> simp
    exact pos
  | entry u j =>
    change ((I.entry u j).map Fin.val).getD n ≤ n
    cases I.entry u j with
    | none => exact le_rfl
    | some x => exact x.isLt.le

theorem menus {A : Type} (T : Tree n A p) :
    ∃ S : Finset A, S.card ≤ (n+1)^p ∧ ∀ I : Input n, (T.run I).1 ∈ S := by
  classical
  induction T with
  | @done t a =>
    refine ⟨{a},?_,fun _ => mem_singleton_self _⟩
    rw [card_singleton]
    exact Nat.one_le_pow _ _ (by omega)
  | @call t q next ih =>
    let S := fun j => (ih j).choose
    have u (j : ℕ) := (ih j).choose_spec
    refine ⟨(range (n+1)).biUnion S,?_,?_⟩
    · have h := card_biUnion_le_card_mul (range (n+1)) S ((n+1)^t) (fun j _ => (u j).1)
      rwa [card_range,← pow_succ'] at h
    · intro I
      exact mem_biUnion.mpr ⟨I.reply q,mem_range.mpr (Nat.lt_succ_of_le (reply_le I q)),
        (u _).2 I⟩

noncomputable def identify (J : Input n) (d : Vertex n → Vertex n → Tree n Bool 0) :
    Graph (Vertex n) :=
  univ.filter fun e => e.1 < e.2 ∧ ((d e.1 e.2).run J).1 = true

theorem identified (I J : Input n) (T : Program n p 0) (k : ℕ)
    (tree : TreeGraph I.graph) (ok : Correct I T k false) :
    identify J (T.run I).1 = I.graph := by
  obtain ⟨H,span,_,good⟩ := ok
  have all : H = I.graph := by
    refine Subset.antisymm span.1 ?_
    intro e he
    by_contra miss
    have sub : H ⊆ I.graph.erase e := fun a ha =>
      mem_erase.mpr ⟨fun eq => miss (eq ▸ ha),span.1 ha⟩
    exact indispensable tree.2.1 he (((span.2 e.1 e.2).mp (.edge he)).mono sub)
  subst H
  have same (Q : Tree n Bool 0) : Q.run J = Q.run I := by cases Q; rfl
  ext ⟨v,w⟩
  have a := good v w (by simp)
  unfold respond at a
  simp only [identify,mem_filter,mem_univ,true_and,same,a]
  by_cases h : v < w
  · simp [h,key,min_eq_left h.le,max_eq_right h.le]
  · exact iff_of_false (fun g => h g.1) (fun g => h (I.simple _ g))

def realizes (T : Program n p 0) (k : ℕ) (G : Graph (Vertex n)) :=
  ∃ I : Input n, I.graph = G ∧ Correct I T k false

open Classical in
noncomputable def hits (T : Program n p 0) (k : ℕ) :=
  ((trees n).filter (realizes T k)).card

theorem few (T : Program n p 0) (k : ℕ) : hits T k ≤ (n+1)^p := by
  classical
  let J := rowOrder (n:=n) ∅ (by simp [Simple])
  obtain ⟨S,hS,all⟩ := menus T
  have sub : (trees n).filter (realizes T k) ⊆ S.image (identify J) := by
    intro G hg
    obtain ⟨tree,I,rfl,ok⟩ := mem_filter.mp hg
    exact mem_image.mpr ⟨_,all I,identified I J T k ((mem_trees _).mp tree) ok⟩
  exact (card_le_card sub).trans (card_image_le.trans hS)

/-- Sum over seeds of the number of trees admitting even one successful
row ordering for that seed. This upper bounds successes for any fixed
row ordering per tree, and even the best seed-dependent ordering. -/
theorem linear (A : Scheme n p 0) (k C : ℕ) (large : 12 ≤ n) (fixed : C ≤ n)
    (success : A.coins.card * (trees n).card ≤
       C * ∑ i ∈ A.coins, hits (A.program i) k) :
    n ≤ 8*p := by
  have bound := sum_le_sum (s:=A.coins) (fun i _ => few (A.program i) k)
  rw [sum_const,nsmul_eq_mul] at bound
  have h := success.trans (Nat.mul_le_mul_left C bound)
  rw [mul_left_comm C] at h
  have c := Nat.le_of_mul_le_mul_left h (card_pos.mpr A.live)
  let m := n/2
  have big : 6 ≤ m := by unfold m; omega
  have a : n+1 ≤ m^2 := by
    have hn : n+1 ≤ 2*m+2 := by unfold m; omega
    nlinarith
  have d := (many (s:=m) (n:=n) (by omega) (by unfold m; omega)
      (by unfold m; omega)).trans c
  have e := d.trans (Nat.mul_le_mul (fixed.trans ((Nat.le_succ n).trans a))
    (Nat.pow_le_pow_left a p))
  rw [← pow_succ',← pow_mul] at e
  have z : m ≤ 2*(p+1) := by
    by_contra! b
    exact (not_lt.mpr e) (pow_lt_pow_right₀ (by omega) b)
  unfold m at z
  omega


open Classical in
noncomputable def order (G : Graph (Vertex n)) : Input n :=
  if h : Simple G then rowOrder G h else rowOrder ∅ (by simp [Simple])

theorem law (A : Scheme n p 0) (k C : ℕ) (large : 12 ≤ n) (fixed : C ≤ n)
    (success : A.coins.card * (trees n).card ≤
       C * ∑ G ∈ trees n, (wins A (order G) k false).card) :
    n ≤ 8*p := by
  classical
  refine linear A k C large fixed (success.trans (Nat.mul_le_mul_left C ?_))
  let indicator := fun G i => if Correct (order G) (A.program i) k false then (1:ℕ) else 0
  have e (G : Graph (Vertex n)) : (wins A (order G) k false).card =
      ∑ i ∈ A.coins, indicator G i := by
    simp [indicator,wins]
  rw [sum_congr rfl (fun G _ => e G),sum_comm]
  apply sum_le_sum
  intro i _
  unfold indicator hits
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply card_le_card
  intro G hg
  obtain ⟨t,a⟩ := mem_filter.mp hg
  have h := ((mem_trees G).mp t).1
  exact mem_filter.mpr ⟨t,order G,by simp [order,h,rowOrder],a⟩

end Spanning.Review87.Trees

