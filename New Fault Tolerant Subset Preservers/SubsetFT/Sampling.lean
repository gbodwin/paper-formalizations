import SubsetFT.LongEscape
namespace SubsetFT.LongEscape
open Rect Transfer
variable {l k d : Nat} {v : V l k} {p : V l k → V l k}
noncomputable abbrev region (l k : Nat) (p : V l k → V l k) :=
  branch (arc l k) (unit _) (node l k 0) p (node l k 1)
abbrev good (l k : Nat) (p : V l k → V l k) :=
  Out (arc l k) (tree (arc l k) p) (unit _) (node l k 0)

theorem stay (hl : 3 ≤ l) (q : Walk (arc l k) (unit _) (node l k 1) v d) :
    1 ≤ v.val ∧ v.val ≤ l := by
  induction q with
  | nil => rw [val (by omega)];omega
  | step _ e ih =>
    cases e <;> rw [val (by omega)] at ih ⊢ <;> omega

theorem trunk (hl : 3 ≤ l) (hk : 2 ≤ k) (out : good l k p) :
    run (tree (arc l k) p) l := by
  have c := classify hl out.1 (out.2 (spine hl hk (Nat.le_refl l)))
  unfold state at c
  rw [val (by omega)] at c
  exact ((c.resolve_right (by omega)).2.resolve_right (by omega)).2

theorem region_iff (hl : 3 ≤ l) (hk : 2 ≤ k) (out : good l k p) :
    v ∈ region l k p ↔ 1 ≤ v.val ∧ v.val ≤ l := by
  rw [region,member_branch]
  constructor
  · rintro ⟨_,_,_,q,_⟩
    exact stay hl (q.mono out.1)
  rintro ⟨lo,hi⟩
  have eq : node l k v.val = v := Fin.ext (val (by omega))
  have q := Code.chain (j:=1) (s:=node l k 1) (d:=0) (node l k)
    .nil lo (fun i _ h => trunk hl hk out i (by omega))
  have b := spine hl hk hi
  rw [eq] at q b
  refine ⟨_,_,spine hl hk (by omega),q,?_⟩
  rwa [show 1+(0+(v.val-1)) = v.val by omega]

theorem population (hl : 3 ≤ l) (hk : 2 ≤ k) (out : good l k p) :
    (region l k p).length = l := by
  let L := (List.range l).map (fun i => node l k (i+1))
  have nd : L.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj ne e
    simp only [List.mem_range] at hi hj
    exact ne (Nat.succ.inj (inj (by omega) (by omega) e))
  have sub : L ⊆ region l k p := by
    intro x h
    obtain ⟨i,a,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at a
    rw [region_iff hl hk out,val (by omega)]
    omega
  have rev : region l k p ⊆ L := by
    intro x h
    have := (region_iff hl hk out).mp h
    exact List.mem_map.mpr ⟨x.val-1,List.mem_range.mpr (by omega),Fin.ext (by rw [val (by omega)];omega)⟩
  have z : (region l k p).length = L.length :=
    Nat.le_antisymm (branch_nd.length_le_of_subset rev) (nd.length_le_of_subset sub)
  simpa [L] using z

def middle (l k : Nat) := (List.range (k+1)).map fun i => node l k (l+1+i)
def raw (l k : Nat) := (List.range k).map fun i =>
  (node l k (l+1+i),node l k (l+1+(i+1)))

theorem miss (hl : 3 ≤ l) (hk : 2 ≤ k) (out : good l k p) :
    (middle l k).length = k+1 ∧ (middle l k).Nodup ∧
    ∀ W, W ⊆ region l k p → ∀ x, x ∈ W → x ∉ middle l k := by
  refine ⟨by simp [middle],?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj ne e
    simp only [List.mem_range] at hi hj
    exact ne (Nat.add_left_cancel (inj (by omega) (by omega) e))
  intro W sub x h g
  have a := (region_iff hl hk out).mp (sub h)
  obtain ⟨i,e,rfl⟩ := List.mem_map.mp g
  rw [List.mem_range] at e
  rw [val (by omega)] at a
  omega

theorem arcs (hl : 3 ≤ l) (hk : 2 ≤ k) (out : good l k p) :
    (raw l k).Nodup ∧ (raw l k).length = k ∧
    (∀ H, Sub H (fail l k) → ∀ d, Walk H (unit _) (node l k 0) (node l k 3) d →
       ∀ e, e ∈ raw l k → H e.1 e.2) ∧
    ∀ e, e ∈ raw l k → tree (arc l k) p e.1 e.2 := by
  refine ⟨?_,by simp [raw],?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj ne e
    simp only [List.mem_range] at hi hj
    have eq : node l k (l+1+i) = node l k (l+1+j) := congrArg Prod.fst e
    exact ne (Nat.add_left_cancel (inj (by omega) (by omega) eq))
  · intro H h d q e g
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp g
    exact (outside hl h q).2.1.2 i (List.mem_range.mp hi)
  have best : Best (arc l k) (unit _) (node l k 0) (node l k (l+1+k)) (1+k) := by
    constructor
    · have q := Code.chain (j:=0) (s:=node l k 0) (H:=arc l k) (d:=1)
        (fun i => node l k (l+1+i)) (.step .nil arc.enter) (Nat.zero_le k)
        (fun i _ h => arc.outer _ h)
      simpa using q
    intro d q
    have c := classify hl (fun _ _ h => h) q
    unfold state at c
    rw [val (by omega)] at c
    omega
  have c := classify hl out.1 (out.2 best)
  unfold state at c
  rw [val (by omega),Nat.add_sub_cancel_left] at c
  intro e g
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp g
  exact (c.resolve_left (by omega)).2.2.2 i (List.mem_range.mp hi)
end SubsetFT.LongEscape
