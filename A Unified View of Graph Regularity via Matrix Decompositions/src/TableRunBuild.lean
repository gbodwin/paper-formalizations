import TableRun
open Finset
namespace GraphRegularity.TableRun
open DPTime GraphRegularity.Dynamic
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

def merge (X Y : List (Finset V)) := X.flatMap fun a => Y.map (fun b => a ∪ b)

omit [Fintype V] in
theorem merge_length (X Y : List (Finset V)) : (merge X Y).length = X.length*Y.length := by
  induction X with
  | nil => simp [merge]
  | cons a X ih =>
    unfold merge at *
    simp [ih,Nat.succ_mul,add_comm]

omit [Fintype V] in
theorem merge_mem {X Y : List (Finset V)} {S : Finset V} :
    S ∈ merge X Y ↔ ∃ a ∈ X, ∃ b ∈ Y, a ∪ b = S := by
  simp [merge]

def labels : Dynamic.Tree V → Finset V
  | .leaf v => {v}
  | .fork l r => labels l ∪ labels r

omit [Fintype V] in
theorem labels_eq (t : Dynamic.Tree V) : labels t = nodes t := by
  induction t with
  | leaf v => rfl
  | fork l r ih jh => ext; simp [labels,nodes,ih,jh]

variable (w : V → ℚ) (C : Fin r → Cut V) (d : ℕ)

def build : Dynamic.Tree V → List (Finset V) × ℕ
  | .leaf v => ([∅,{v}],0)
  | .fork l r =>
    let x := build l
    let y := build r
    let t := compress (compareKeys w C d (labels l ∪ labels r)) (merge x.1 y.1)
    (t.1,x.2+y.2+t.2)

omit [DecidableEq V] in
theorem local_keys (U : Finset V) (F : List (Finset V)) :
    let T := (compress (compareKeys w C d U) F).1
    T ⊆ F ∧ (T.map (qCode w C d U)).Nodup ∧
    ∀ S ∈ F, ∃ R ∈ T, qCode w C d U R = qCode w C d U S :=
  compress_keys _ _ (cmp_iff w C d U) F

theorem size (t : Dynamic.Tree V) :
    (build w C d t).1.length ≤ (Fintype.card V+1)*(d+1)^(2*r) := by
  cases t with
  | leaf v =>
    have hv := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨v⟩)
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos d) _))
    simp only [build,List.length_cons,List.length_nil]
    omega
  | fork l s =>
    let U := labels l ∪ labels s
    let F := merge (build w C d l).1 (build w C d s).1
    have h := (local_keys w C d U F).2.1
    have z := List.toFinset_card_of_nodup h
    have bound := Finset.card_le_univ ((compress (compareKeys w C d U) F).1.map (qCode w C d U)).toFinset
    rw [z,List.length_map,Fintype.card_prod,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,mul_comm r] at bound
    exact bound

theorem sound (t : Dynamic.Tree V) : ∀ S ∈ (build w C d t).1, S ⊆ nodes t := by
  induction t with
  | leaf v =>
    intro S hs
    simp [build] at hs
    rcases hs with rfl|rfl <;> simp [nodes]
  | fork l s ih jh =>
    intro S hs
    let U := labels l ∪ labels s
    let F := merge (build w C d l).1 (build w C d s).1
    obtain ⟨X,hx,Y,hy,rfl⟩ := merge_mem.mp ((local_keys w C d U F).1 hs)
    rw [← labels_eq,labels,labels_eq,labels_eq]
    exact union_subset_union (ih X hx) (jh Y hy)

theorem covers_join {e : V → ℝ} (hw : ∀ i, (w i:ℝ) = e i)
    {l s : Dynamic.Tree V} {X Y : Finset V}
    (hx : X ∈ (build w C d l).1) (hy : Y ∈ (build w C d s).1) :
    ∃ T ∈ (build w C d (.fork l s)).1,
      code (g e C) d (nodes l ∪ nodes s) T = code (g e C) d (nodes l ∪ nodes s) (X ∪ Y) := by
  let F := merge (build w C d l).1 (build w C d s).1
  have hu : X ∪ Y ∈ F := merge_mem.mpr ⟨X,hx,Y,hy,rfl⟩
  obtain ⟨T,ht,g⟩ := (local_keys w C d (labels l ∪ labels s) F).2.2 _ hu
  rw [code_transfer hw,code_transfer hw,labels_eq,labels_eq] at g
  exact ⟨T,ht,g⟩

end GraphRegularity.TableRun
