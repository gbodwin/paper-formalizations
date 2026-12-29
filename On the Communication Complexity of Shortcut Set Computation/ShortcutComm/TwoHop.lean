import ShortcutComm.Graph
import ShortcutComm.Protocol

/-! The balanced two-hop construction needed in Algorithm 1 and Lemma 28.
One round joins every earlier vertex to the middle vertex and the middle
vertex to every later vertex. The remaining subproblems are disjoint. -/

namespace ShortcutComm
variable {V : Type} {x y : V} {G H : Graph V}

def Ahead (G : Graph V) : Graph V := fun x y => x ≠ y ∧ Reach G x y

theorem DAG.antisymm (hg : DAG G) (a : Reach G x y) (b : Reach G y x) : x = y := by
  obtain ⟨_, w⟩ := a
  cases w with
  | nil => rfl
  | cons e t => exact False.elim (hg e (t.reach.trans b))

theorem DAG.no_back (hg : DAG G) (h : Ahead G x y) : ¬Reach G y x :=
  fun a => h.1 (hg.antisymm h.2 a)

theorem DAG.closure (hg : DAG G) : DAG (Ahead G) :=
  fun _ _ h w => hg.no_back h (w.lift fun _ _ e => e.2)

abbrev Edges (V : Type) := Finset (V × V)

def rel (s : Edges V) : Graph V := fun x y => (x,y) ∈ s

theorem rel_mono {s t : Edges V} (hs : s ⊆ t) : rel s ≤ rel t :=
  fun _ _ h => hs h

variable [DecidableEq V]

theorem rel_union (s t : Edges V) : rel (s ∪ t) = rel s ⊔ rel t := by
  funext x y
  exact propext Finset.mem_union

theorem edgeCount_rel [Fintype V] (s : Edges V) : edgeCount (rel s) = s.card := by
  unfold edgeCount
  apply congrArg Finset.card
  ext e
  simp [rel]

namespace TwoHop

def stars (l : List V) (r : V) (u : List V) : Edges V :=
  l.toFinset.image (fun x => (x,r)) ∪ u.toFinset.image (fun y => (r,y))

theorem stars_card (l : List V) (r : V) (u : List V) :
    (stars l r u).card ≤ l.length + u.length :=
  le_trans (Finset.card_union_le _ _) (Nat.add_le_add
    (le_trans Finset.card_image_le (List.toFinset_card_le _))
    (le_trans Finset.card_image_le (List.toFinset_card_le _)))

theorem to_hub {l : List V} (r : V) (u : List V) (hx : x ∈ l) : rel (stars l r u) x r :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,rfl⟩)

theorem from_hub (l : List V) (r : V) {u : List V} (hy : y ∈ u) : rel (stars l r u) r y :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,List.mem_toFinset.mpr hy,rfl⟩)

def build : ℕ → List V → Edges V
  | 0, _ => ∅
  | k+1, p =>
    let l := p.take (p.length / 2)
    match p.drop (p.length / 2) with
    | [] => ∅
    | r :: u => stars l r u ∪ (build k l ∪ build k u)

structure Spec (G : Graph V) (p : List V) (S : Edges V) : Prop where
  sound : rel S ≤ Ahead G
  hops : ∀ x ∈ p, ∀ y ∈ p, Reach G x y → Within (rel S) 2 x y

theorem combine {l u : List V} {r : V} {s t : Edges V}
    (hg : DAG G) (hp : (l ++ r :: u).Pairwise (Ahead G))
    (hs : Spec G l s) (ht : Spec G u t) :
    Spec G (l ++ r :: u) (stars l r u ∪ (s ∪ t)) := by
  obtain ⟨_,hp',cross⟩ := List.pairwise_append.mp hp
  have right := (List.pairwise_cons.mp hp').1
  have left (x) (hx : x ∈ l) := cross x hx r List.mem_cons_self
  have sound : rel (stars l r u) ≤ Ahead G := by
    intro a b he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨x,hx,h⟩ := Finset.mem_image.mp he
      cases h
      exact left _ (List.mem_toFinset.mp hx)
    · obtain ⟨y,hy,h⟩ := Finset.mem_image.mp he
      cases h
      exact right _ (List.mem_toFinset.mp hy)
  constructor
  · rw [rel_union,rel_union]
    exact sup_le sound (sup_le hs.sound ht.sound)
  · rw [rel_union,rel_union]
    intro x hx y hy w
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hy with hy | hy
      · exact (hs.hops x hx y hy w).mono (le_trans le_sup_left le_sup_right)
      · rcases List.mem_cons.mp hy with hy | hy
        · subst y
          exact (Walk.single (to_hub r u hx)).within (by decide) |>.mono le_sup_left
        · exact ((Walk.single (to_hub r u hx)).snoc (from_hub l r hy)).within le_rfl
            |>.mono le_sup_left
    · rcases List.mem_append.mp hy with hy | hy
      · exact False.elim (hg.no_back (cross y hy x hx) w)
      rcases List.mem_cons.mp hx with hx | hx
      · subst x
        rcases List.mem_cons.mp hy with hy | hy
        · subst y; exact ⟨0, by decide, .nil _⟩
        · exact (Walk.single (from_hub l r hy)).within (by decide) |>.mono le_sup_left
      · rcases List.mem_cons.mp hy with hy | hy
        · subst y
          exact False.elim (hg.no_back (right _ hx) w)
        · exact (ht.hops x hx y hy w).mono (le_trans le_sup_right le_sup_right)

/-- A path with fewer than 2^k vertices needs at most k edges per vertex. -/
theorem build_spec (hg : DAG G) (k : ℕ) (p : List V) (hp : p.Pairwise (Ahead G))
    (hn : p.length < 2^k) :
    Spec G p (build k p) ∧ (build k p).card ≤ k * p.length := by
  induction k generalizing p with
  | zero =>
    rw [Nat.pow_zero] at hn
    have he := List.eq_nil_of_length_eq_zero (show p.length = 0 by omega)
    subst p
    exact ⟨⟨fun _ _ h => False.elim (Finset.notMem_empty _ h),by simp⟩,by simp [build]⟩
  | succ k ih =>
    rw [build]
    let l := p.take (p.length/2)
    have hl : l.length = p.length/2 := by simp [l,Nat.min_eq_left (by omega : p.length/2 ≤ p.length)]
    have he := List.take_append_drop (p.length / 2) p
    rw [Nat.pow_succ] at hn
    cases hd : p.drop (p.length/2) with
    | nil =>
      have hd' := congrArg List.length hd
      rw [List.length_drop,List.length_nil] at hd'
      have hnil := List.eq_nil_of_length_eq_zero (show p.length = 0 by omega)
      refine ⟨⟨fun _ _ h => False.elim (Finset.notMem_empty _ h),?_⟩, Nat.zero_le _⟩
      simp [hnil]
    | cons r u =>
      rw [hd] at he
      change l ++ r :: u = p at he
      have hlens := congrArg List.length he
      rw [List.length_append,List.length_cons] at hlens
      have hp' : (l ++ r :: u).Pairwise (Ahead G) := he.symm ▸ hp
      obtain ⟨pl,pr,_⟩ := List.pairwise_append.mp hp'
      obtain ⟨sl,cl⟩ := ih l pl (by omega)
      obtain ⟨su,cu⟩ := ih u (List.pairwise_cons.mp pr).2 (by omega)
      refine ⟨?_,?_⟩
      · exact Eq.mp (congrArg (fun q => Spec G q (stars l r u ∪ (build k l ∪ build k u))) he)
          (combine hg hp' sl su)
      · apply le_trans (Finset.card_union_le _ _)
        apply le_trans (Nat.add_le_add (stars_card l r u)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add cl cu)))
        rw [← Nat.mul_add, Nat.succ_mul]
        have := Nat.mul_le_mul_left k (show l.length + u.length ≤ p.length by omega)
        omega

end TwoHop
end ShortcutComm
