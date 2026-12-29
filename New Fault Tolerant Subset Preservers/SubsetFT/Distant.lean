import SubsetFT.Outside
namespace SubsetFT.Sharp
open Rect Directed
variable {n L : Nat} {G H : Rel n} {u v : Fin n} {a : Nat}

/-- Preserve all pairs whose finite optimum is long in one common graph.
Each indispensable arc can be counted at every vertex on a witnessing path. -/
def Far (G : Rel n) (L : Nat) (D : Edges n) :=
  ∀ u v a, Best G (unit n) u v a → L < a → Walk (keep G D) (unit n) u v a

theorem thin (G : Rel n) (L : Nat) :
    ∃ D : Edges n, D.Nodup ∧ Far G L D ∧ ∀ e, e ∈ D → ¬Far G L (D.erase e) := by
  classical
  let g : Matrix n := fun u v => decide (G u v)
  have ok : Far G L (candidates g) := by
    intro u v a h _
    apply h.1.mono
    intro i j e
    exact ⟨e,List.mem_filter.mpr ⟨cross_mem.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,
      by simp [g,e]⟩⟩
  suffices ∀ m, ∀ D : Edges n, D.length = m → D.Nodup → Far G L D →
      ∃ D : Edges n, D.Nodup ∧ Far G L D ∧ ∀ e, e ∈ D → ¬Far G L (D.erase e) from
    this _ _ rfl (candidates_nd g) ok
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro D len nd h
    by_cases yes : ∃ e, e ∈ D ∧ Far G L (D.erase e)
    · obtain ⟨e,he,ok'⟩ := yes
      have lt : (D.erase e).length < m := by
        have := List.length_pos_of_mem he
        rw [List.length_erase_of_mem he]
        omega
      exact ih _ lt _ rfl (nd.erase _) ok'
    exact ⟨D,nd,h,fun e he k => yes ⟨e,he,k⟩⟩

theorem massFloor {I : Type} (E : List I) (f : I → Nat)
    (h : ∀ i, i ∈ E → L ≤ f i) : E.length*L ≤ (E.map f).sum := by
  induction E with
  | nil => simp
  | cons i E ih =>
    have a := h i List.mem_cons_self
    have b := ih (fun _ w => h _ (List.mem_cons_of_mem _ w))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem longPairs (G : Rel n) (L : Nat) :
    ∃ D : Edges n, D.length*L ≤ n*(2*n) ∧ Far G L D := by
  classical
  obtain ⟨D,nd,ok,forced⟩ := thin G L
  let H := keep G D
  let B := fun z => Classical.choose (bothTrees (positive H) z)
  have spec : ∀ z, (B z).length ≤ 2*n ∧ Base H (unit n) z (B z) :=
    fun z => Classical.choose_spec (bothTrees (positive H) z)
  have pick : ∀ e, ∃ V : Hit.V n, e ∈ D → V.Nodup ∧ L ≤ V.length ∧
      ∀ z, z ∈ V → e ∈ B z := by
    intro e
    by_cases he : e ∈ D
    · have witness : ∃ i j d, Best G (unit n) i j d ∧ L < d ∧
          ¬Walk (keep G (D.erase e)) (unit n) i j d := by
        apply Classical.byContradiction
        intro no
        exact forced e he (fun i j d h lt => Classical.byContradiction
          (fun bad => no ⟨i,j,d,h,lt,bad⟩))
      obtain ⟨i,j,d,h,lt,no⟩ := witness
      have k : Best H (unit n) i j d :=
        ⟨ok i j d h lt,fun _ q => h.2 (q.mono (fun _ _ g => g.1))⟩
      have pos : Positive H (refineCost (unit n)) :=
        fun _ _ _ z => Nat.not_succ_le_zero 0 z.1
      rcases interior pos (raiseBest k) with ⟨_,eq⟩|⟨_,V,hv,len,path⟩
      · have : d = 0 := congrArg Refined.hops eq
        omega
      change V.length+1 = d at len
      refine ⟨V,fun _ => ⟨hv,by omega,?_⟩⟩
      intro z hz
      obtain ⟨_,_,a,b,p,q,eq,_⟩ := path z hz
      have r := hubWalk (spec z).2 k ⟨_,_,p.drop,q.drop,congrArg Refined.cost eq⟩
      apply Classical.byContradiction
      intro bad
      apply no
      exact r.mono (fun x y w => ⟨w.1.1,(List.mem_erase_of_ne
        (fun t : (x,y) = e => bad (t ▸ w.2))).mpr w.1.2⟩)
    exact ⟨[],fun h => False.elim (he h)⟩
  let W := fun e => Classical.choose (pick e)
  have count : ∀ z, z ∈ List.finRange n → loads D W z ≤ 2*n := by
    intro z _
    apply Nat.le_trans _ (spec z).1
    apply (nd.sublist List.filter_sublist).length_le_of_subset
    intro e he
    obtain ⟨a,b⟩ := List.mem_filter.mp he
    exact (Classical.choose_spec (pick e) a).2.2 z (of_decide_eq_true b)
  have m := traffic D W (List.finRange n) (fun e he =>
    ⟨(Classical.choose_spec (pick e) he).1,fun _ _ => List.mem_finRange _⟩)
  have upper := sumBound _ _ _ count
  rw [List.length_finRange] at upper
  exact ⟨D,Nat.le_trans (massFloor _ _ (fun e he =>
    (Classical.choose_spec (pick e) he).2.1)) (Nat.le_trans m upper),ok⟩
end SubsetFT.Sharp
