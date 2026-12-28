import RestorableShortestPaths.CoreDigits
import Mathlib.Data.List.Nodup

/-! Appendix B. Vertices are binary words stored with the newest letter at
the front. The all-ones spine and its zero branches implement each comb of
the paper without identifying intermediate vertices. -/
namespace RestorableShortestPaths.AppendixTree

abbrev Node := List Bool

def tree : Graph Node where
  adj x y := (∃ b, y=b::x) ∨ (∃ b, x=b::y)
  symm := fun h => h.symm
  loopless := by
    rintro x (⟨b,h⟩|⟨b,h⟩) <;> have := congrArg List.length h <;> simp at this

/-- Edge list from a vertex back to the root. -/
def toRoot : Node → Route Node
  | [] => []
  | b::w => (b::w,w)::toRoot w

theorem rootWalk (w : Node) : Walk tree w [] (toRoot w) := by
  induction w with
  | nil => exact .nil _
  | cons b w ih => exact .cons (Or.inr ⟨b,rfl⟩) ih

theorem vertex_depth {w v : Node} (h : v ∈ vertices [] (toRoot w)) :
    v.length ≤ w.length := by
  induction w with
  | nil => simpa [toRoot,vertices] using h
  | cons b w ih =>
    change v ∈ (b::w)::vertices [] (toRoot w) at h
    rcases List.mem_cons.mp h with rfl|hh
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (ih hh)

theorem rootSimple (w : Node) : Simple [] (toRoot w) := by
  induction w with
  | nil => simp [toRoot,Simple,vertices]
  | cons b w ih =>
    exact simple_cons.mpr ⟨fun h => by have k := vertex_depth h; simp at k; omega,ih⟩

theorem only_root_path {s : Node} {p : Route Node} (hw : Walk tree s [] p)
    (hs : Simple [] p) : p = toRoot s := by
  induction p generalizing s with
  | nil => rw [hw.nil_eq]; rfl
  | cons a p ih =>
    obtain ⟨u,v⟩ := a
    obtain ⟨rfl,ha,hp⟩ := hw.uncons
    obtain ⟨hn,hs'⟩ := simple_cons.mp hs
    have he := ih hp hs'
    rcases ha with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · subst p
      exfalso
      exact hn (List.mem_cons_of_mem _ (rootWalk _).start_mem)
    · rw [he]; rfl

theorem rev_vertices {G : Graph Node} {s t : Node} {p : Route Node} (hw : Walk G s t p) :
    vertices s (rev p) = (vertices t p).reverse := by
  induction hw with
  | nil => simp [vertices]
  | @cons s v t p ha hp ih =>
    rw [rev_cons]
    change (rev p ++ [(v,s)]).map Prod.fst ++ [s] = (s :: vertices t p).reverse
    simpa [vertices, List.append_assoc] using congrArg (· ++ [s]) ih

theorem from_root_unique {v : Node} {p : Route Node} (hw : Walk tree [] v p)
    (hs : Simple v p) : p=rev (toRoot v) := by
  have h : Simple [] (rev p) := by
    unfold Simple
    rw [rev_vertices hw]
    exact List.nodup_reverse.mpr hs
  simpa using congrArg rev (only_root_path hw.reverse h)

@[simp] theorem root_length (w : Node) : (toRoot w).length=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [toRoot,ih]

/-- The d possible leaves of one comb share depth d. A child with index
i follows i one-edges and then takes a zero-edge to its private branch. -/
def block {d : ℕ} (i : Fin d) : Node :=
  List.replicate i.val true ++ false :: List.replicate (d-(i.val+1)) false

@[simp] theorem block_length {d : ℕ} (i : Fin d) : (block i).length = d := by
  simp [block]
  omega

theorem ones_prefix (j k : ℕ) (t : Node) :
    List.replicate j true <+: (List.replicate k true ++ false::t) ↔ j ≤ k := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    cases k with
    | zero => simp [List.replicate_succ]
    | succ k => simp [List.replicate_succ,ih]

theorem blocks_cross {d : ℕ} (j k : Fin d) (tail : Node) :
    List.replicate (j.val+1) true <+: block k ++ tail ↔ j < k := by
  change _ ↔ j.val+1 ≤ k.val
  simpa [block,List.append_assoc] using ones_prefix (j.val+1) k.val
    (List.replicate (d-(k.val+1)) false ++ tail)

theorem block_injective {d : ℕ} : Function.Injective (@block d) := by
  intro i j he
  by_contra hn
  have hne : i.val ≠ j.val := fun h => hn (Fin.ext h)
  rcases (show i.val < j.val ∨ j.val < i.val by omega) with h|h
  · have hc := (blocks_cross i j []).mpr h
    rw [←he] at hc
    exact (Nat.lt_irrefl i.val) ((blocks_cross i i []).mp hc)
  · have hc := (blocks_cross j i []).mpr h
    rw [he] at hc
    exact (Nat.lt_irrefl j.val) ((blocks_cross j j []).mp hc)

theorem block_prefix {d : ℕ} (i j : Fin d) (v w : Node) :
    block i ++ v <+: block j ++ w ↔ i=j ∧ v <+: w := by
  constructor
  · rintro ⟨z,h⟩
    rw [List.append_assoc] at h
    have eq := List.append_inj h ((block_length i).trans (block_length j).symm)
    exact ⟨block_injective eq.1, z, eq.2⟩
  · rintro ⟨rfl,z,rfl⟩
    exact ⟨z,List.append_assoc ..⟩

/-- A leaf picks one branch at each recursive level. -/
inductive Leaf : List ℕ → Type where
  | stop : Leaf []
  | branch {d : ℕ} {ds : List ℕ} (i : Fin d) (rest : Leaf ds) : Leaf (d::ds)

def Leaf.word : {ds : List ℕ} → Leaf ds → Node
  | _,.stop => []
  | _,.branch i rest => block i ++ rest.word

@[simp] theorem leaf_depth {ds : List ℕ} (p : Leaf ds) : p.word.length = ds.sum := by
  induction p with
  | stop => rfl
  | branch i rest ih => simp [Leaf.word,ih]

/-- A nonterminal spine edge is identified by the full word of its child.
For the last branch this level contributes the empty fault set. -/
def Leaf.labels : {ds : List ℕ} → Leaf ds → List Node
  | _,.stop => []
  | d::_,.branch i p =>
    let tail := p.labels.map (block i ++ ·)
    if i.val+1 < d then List.replicate (i.val+1) true :: tail else tail

theorem fault_budget {ds : List ℕ} (p : Leaf ds) : p.labels.length ≤ ds.length := by
  induction p with
  | stop => exact Nat.zero_le _
  | branch i rest ih =>
    unfold Leaf.labels
    split <;> simp <;> omega

def Leaf.before : {ds : List ℕ} → Leaf ds → Leaf ds → Prop
  | _,.stop,.stop => False
  | _,.branch i p,.branch j q => i<j ∨ (i=j ∧ p.before q)

/-- Exact directional cut criterion. All and only paths strictly later in
lexicographic order traverse an edge of the selected leaf's fault label. -/
theorem labels_cut {ds : List ℕ} (p q : Leaf ds) :
    (∃ a ∈ p.labels, a <+: q.word) ↔ p.before q := by
  induction p with
  | stop => cases q; simp [Leaf.labels,Leaf.before]
  | @branch d ds i p ih =>
    cases q with
    | branch j q =>
      simp only [Leaf.labels,Leaf.word,Leaf.before]
      have tail : (∃ a ∈ p.labels.map (block i ++ ·), a <+: block j ++ q.word) ↔
          i=j ∧ p.before q := by
        constructor
        · rintro ⟨a,ha,hh⟩
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
          have h := (block_prefix i j z q.word).mp hh
          exact ⟨h.1,(ih q).mp ⟨z,hz,h.2⟩⟩
        · rintro ⟨he,hb⟩
          obtain ⟨z,hz,hp⟩ := (ih q).mpr hb
          exact ⟨_,List.mem_map_of_mem hz,(block_prefix ..).mpr ⟨he,hp⟩⟩
      split
      · constructor
        · rintro ⟨a,hm,ha⟩
          rcases List.mem_cons.mp hm with rfl|hm
          · exact Or.inl ((blocks_cross ..).mp ha)
          · exact Or.inr (tail.mp ⟨a,hm,ha⟩)
        · rintro (hl|hr)
          · exact ⟨_,List.mem_cons_self,(blocks_cross ..).mpr hl⟩
          · obtain ⟨a,ha,hh⟩ := tail.mpr hr
            exact ⟨a,List.mem_cons_of_mem _ ha,hh⟩
      · rename_i last
        have hn : ¬i<j := by have := j.isLt; change ¬ i.val<j.val; omega
        simpa only [hn,false_or] using tail

theorem member_down (b : Bool) (u w : Node) :
    (b::u,u) ∈ toRoot w ↔ (b::u) <:+ w := by
  induction w with
  | nil => simp [toRoot]
  | cons c w ih =>
    rw [toRoot,List.mem_cons,ih,List.suffix_cons_iff]
    simp [Prod.mk.injEq]

theorem down_length {a : Arc Node} {w : Node} (h : a ∈ toRoot w) :
    a.1.length=a.2.length+1 := by
  induction w with
  | nil => simp [toRoot] at h
  | cons c w ih =>
    rcases List.mem_cons.mp h with rfl|ht
    · rfl
    · exact ih ht

def edgeOf (a : Node) : Arc Node := (a.reverse,a.reverse.tail)

theorem uses {a : Node} (hn : a ≠ []) (w : Node) :
    ¬Avoids (toRoot w.reverse) (edgeOf a) ↔ a <+: w := by
  rw [not_avoids,←List.reverse_suffix]
  have hne : a.reverse ≠ [] := by simpa using hn
  cases h : a.reverse with
  | nil => contradiction
  | cons b u =>
    simp only [edgeOf,h,List.tail_cons,Prod.swap_prod_mk]
    have no : (u,b::u) ∉ toRoot w.reverse := by
      intro hh
      have := down_length hh
      simp at this
      omega
    simp only [no,or_false,member_down]

theorem labels_nonempty {ds : List ℕ} (p : Leaf ds) :
    ∀ a ∈ p.labels, a ≠ [] := by
  induction p with
  | stop => simp [Leaf.labels]
  | branch i p ih =>
    intro a ha
    have child : ∀ z ∈ p.labels.map (block i ++ ·), z ≠ [] := by
      rintro z hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      intro empty
      exact ih v hv (List.append_eq_nil_iff.mp empty).2
    unfold Leaf.labels at ha
    split at ha
    · rcases List.mem_cons.mp ha with rfl|ht
      · simp [List.replicate_succ]
      · exact child _ ht
    · exact child _ ha

def Leaf.faults {ds : List ℕ} (p : Leaf ds) : Route Node := p.labels.map edgeOf
def Leaf.path {ds : List ℕ} (p : Leaf ds) : Route Node := rev (toRoot p.word.reverse)

/-- Actual undirected edge cuts on the root-to-leaf path of the comb. -/
theorem physical_cut {ds : List ℕ} (p q : Leaf ds) :
    (∃ e ∈ p.faults, ¬Avoids q.path e) ↔ p.before q := by
  rw [←labels_cut]
  constructor
  · rintro ⟨e,hm,he⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact ⟨a,ha,(uses (labels_nonempty p _ ha) q.word).mp (by simpa [Leaf.path] using he)⟩
  · rintro ⟨a,ha,hp⟩
    exact ⟨_,List.mem_map_of_mem ha,by
      simpa [Leaf.path] using (uses (labels_nonempty p _ ha) q.word).mpr hp⟩

private theorem walk_without_iff {V : Type} {G : Graph V} {s t : V} {p : Route V}
    (F : Route V) : Walk (G.without F) s t p ↔ Walk G s t p ∧ ∀ e ∈ F, Avoids p e := by
  induction F with
  | nil => simp
  | cons e F ih =>
    constructor
    · intro hw
      have h := ih.mp hw.of_delete.1
      exact ⟨h.1,List.forall_mem_cons.mpr ⟨hw.of_delete.2,h.2⟩⟩
    · rintro ⟨h,k⟩
      obtain ⟨he,hF⟩ := List.forall_mem_cons.mp k
      exact (ih.mpr ⟨h,hF⟩).delete he

/-- Positive version of Appendix B's cut assertions. The surviving leaves
form the inclusive initial segment in lexicographic order. The path data
and deletions use actual undirected edges in the binary prefix tree. -/
theorem lexicographic_survival {ds : List ℕ} (p q : Leaf ds) :
    Walk (tree.without p.faults) [] q.word.reverse q.path ↔ ¬p.before q := by
  rw [walk_without_iff,←physical_cut]
  have base : Walk tree [] q.word.reverse q.path := (rootWalk q.word.reverse).reverse
  constructor
  · rintro ⟨_,h⟩ ⟨e,he,hbad⟩
    exact hbad (h e he)
  · intro h
    exact ⟨base,fun e he => Classical.byContradiction fun ha => h ⟨e,he,ha⟩⟩

theorem uniform_path_length {ds : List ℕ} (p : Leaf ds) : p.path.length=ds.sum := by
  simp [Leaf.path]

theorem actual_fault_budget {ds : List ℕ} (p : Leaf ds) : p.faults.length ≤ ds.length := by
  simpa [Leaf.faults] using fault_budget p

end RestorableShortestPaths.AppendixTree
