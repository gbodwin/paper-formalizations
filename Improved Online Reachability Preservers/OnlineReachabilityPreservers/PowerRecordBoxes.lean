import OnlineReachabilityPreservers.PowerRecordExamples
import OnlineReachabilityPreservers.LayerSupportGluing
import OnlineReachabilityPreservers.ExtremalCopyBounds

/-! Transferring cleaning witnesses to two-dimensional intervals of exact budgets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
variable {n p N P k : ℕ} {half : Bool}

/-- Keep the first copy and an arbitrary number of rows of the second.
The order embedding preserves the half-bridge convention. -/
theorem two_copy_literal_extension (paths : Fin p → List (Fin n))
    (dist : Function.Injective paths) (nonempty : ∀ i, paths i ≠ [])
    (simple : ∀ i, (paths i).Nodup) (ok : localOrderAdmissible half k paths)
    (room : 2*n ≤ N) (lo : p ≤ P) (hi : P ≤ 2*p) :
    ∃ out : Fin P → List (Fin N), Function.Injective out ∧
      (∀ i, out i ≠ [] ∧ (out i).Nodup) ∧ localOrderAdmissible half k out ∧
      (∑ i, (paths i).length) ≤ ∑ i, (out i).length := by
  let copies (_ : Fin 2) := paths
  let rows := disjointListFamilies copies
  have ss := disjointListFamilies_simple copies (fun _ => simple)
  have legal := disjointListFamilies_admissible copies (fun _ => simple) (fun _ => ok)
  have inject : Function.Injective rows := by
    intro i j eq
    have fst : (ofLex i).1 = (ofLex j).1 := by
      apply dist
      have h := congrArg (List.map (fun x => (ofLex x).1)) eq
      simpa [rows,disjointListFamilies,copies,List.map_map,Function.comp_def] using h
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (nonempty (ofLex i).1)
    have mem : toLex (x,(ofLex i).2) ∈ rows j := eq ▸ List.mem_map.mpr ⟨x,hx,rfl⟩
    obtain ⟨y,_,h⟩ := List.mem_map.mp mem
    exact ofLex.injective (Prod.ext fst (congrArg (fun z => (ofLex z).2) h).symm)
  let first : Fin p ↪ (Fin p ×ₗ Fin 2) :=
    ⟨fun i => toLex (i,0),fun _ _ eq => congrArg (fun z => (ofLex z).1) eq⟩
  have size (a : ℕ) : Fintype.card (Fin a ×ₗ Fin 2) = 2*a := by
    rw [← Fintype.card_congr (toLex : Fin a × Fin 2 ≃ Fin a ×ₗ Fin 2), Fintype.card_prod]
    simp [mul_comm]
  obtain ⟨T,sub,_,card⟩ := exists_subsuperset_card_eq (subset_univ (univ.map first))
    (by simpa using lo : (univ.map first).card ≤ P) (by rw [card_univ,size]; exact hi)
  let e := T.orderEmbOfFin card
  let part := rows ∘ e
  have valid : localOrderAdmissible half k part := by
    cases half
    · intro j hj
      constructor
      intro b
      exact (legal hj).false (b.mapPaths e e.injective (fun _ _ _ h => h))
    · intro j hj b early
      exact legal hj (b.mapPaths e e.injective (fun _ _ _ h => h)) (e.strictMono early)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n ×ₗ Fin 2) ≤ Fintype.card (Fin N) by rw [size,Fintype.card_fin]; exact room)
  refine ⟨_, (List.map_injective_iff.mpr f.injective).comp (inject.comp e.injective),
    fun i => ⟨?_,(ss _).map f.injective⟩,
    localOrderAdmissible_map_vertex_embedding part (fun _ => ss _) f valid,?_⟩
  · simp [rows,disjointListFamilies,copies,nonempty]
  · simp only [Function.comp_apply,List.length_map]
    calc
      _ = ∑ i ∈ univ.map first, (rows i).length := by
        rw [sum_map]
        simp [first,rows,disjointListFamilies,copies]
        rfl
      _ ≤ ∑ i ∈ T, (rows i).length := sum_le_sum_of_subset sub
      _ = _ := by
        conv_lhs => rw [← T.map_orderEmbOfFin_univ card,sum_map]
        rfl

private theorem stripe_card {a b t : ℕ} (fit : a ≤ t*b) (pos : 0 < t)
    (S : Finset (Fin a)) (c : Fin t) (same : ∀ i ∈ S, i.val % t = c.val) :
    S.card ≤ b := by
  refine card_le_card_of_injOn (fun i => i.val / t) (t := range b) ?_ ?_ |>.trans (card_range b).le
  · intro i _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr
      (i.isLt.trans_le (fit.trans_eq (mul_comm _ _))))
  · intro i hi j hj eq
    exact Fin.ext (by rw [← Nat.mod_add_div i.val t,← Nat.mod_add_div j.val t,
      same i hi,same j hj,show i.val / t = j.val / t from eq])

/-- Restrict to six incidence rectangles, keeping the inherited path order.
Only the smaller indexed maximum is used for the upper bound. -/
theorem six_rectangle_mass_bound {M : ℕ}
    (top : ∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) →
      localOrderAdmissible half k other → (∑ i, (other i).length) ≤ M)
    (vertices : N ≤ 3*n) (count : P ≤ 2*p)
    (paths : Fin P → List (Fin N)) (simple : ∀ i, (paths i).Nodup)
    (ok : localOrderAdmissible half k paths) : (∑ i, (paths i).length) ≤ 6*M := by
  let S := pieceIncidences paths univ
  let color (x : Fin P × Fin N) : Fin 2 × Fin 3 :=
    (⟨x.1.val % 2,Nat.mod_lt _ (by decide)⟩,⟨x.2.val % 3,Nat.mod_lt _ (by decide)⟩)
  have bound (c : Fin 2 × Fin 3) : (S.filter fun x => color x = c).card ≤ M := by
    let T := S.filter fun x => color x = c
    have r : (T.image Prod.fst).card ≤ p := by
      apply stripe_card count (by decide) _ c.1
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact congrArg (fun y => y.1.val) (show color x = c from (mem_filter.mp hx).2)
    have v : (T.image Prod.snd).card ≤ n := by
      apply stripe_card vertices (by decide) _ c.2
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact congrArg (fun y => y.2.val) (show color x = c from (mem_filter.mp hx).2)
    obtain ⟨part,ss,legal,mass⟩ := power_restrict_incidences paths simple ok T (filter_subset _ _)
    obtain ⟨out,so,lo,total⟩ := exists_disjoint_copies_with_budgets (t := 1) part ss legal
      (by simpa using v : 1*(T.image Prod.snd).card ≤ n) (by simpa using r : 1*(T.image Prod.fst).card ≤ p)
    rw [one_mul,mass] at total
    exact total.symm.trans_le (top out so lo)
  calc
    _ = S.card := (pieceIncidences_card simple univ).symm
    _ = ∑ c, (S.filter fun x => color x = c).card :=
      card_eq_sum_card_fiberwise (fun x _ => mem_univ (color x))
    _ ≤ ∑ _c : Fin 2 × Fin 3, M := sum_le_sum fun c _ => bound c
    _ = _ := by simp [sum_const,smul_eq_mul]

/-- For either exclusion convention separately and each cutoff from two,
one common distinct output covers every integer point of a rectangle.
At each point an exact distinct input dominates the output, and even
the indexed maximum is within the same absolute factor of the output. -/
theorem all_cutoffs_large_cleaning_boxes (half : Bool) {r w : ℕ}
    (two : 2 ≤ k) (pr : 0 < r) (big : 10816*r^11 ≤ w) :
    ∃ n ≤ w^6, ∃ p ≤ w^6, 13*r^6 ≤ n ∧ 13*r^6 ≤ p ∧
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
        localOrderAdmissible half k clean ∧ listOutputAverageCaps clean ∧
        ∀ N P : ℕ, 2*n ≤ N → N ≤ 3*n → p ≤ P → P ≤ 2*p →
          (∃ paths : Fin P → List (Fin N), Function.Injective paths ∧
            (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ localOrderAdmissible half k paths ∧
            13*r^6*w^6 ≤ ∑ i, (paths i).length ∧
            (∑ i, (clean i).length) ≤ ∑ i, (paths i).length) ∧
          (∀ other : Fin P → List (Fin N), (∀ i, (other i).Nodup) →
            localOrderAdmissible half k other →
            (∑ i, (other i).length) ≤ (6*(18*(25600*(4*(2*4^11)^2))))*(∑ i, (clean i).length)) := by
  obtain ⟨n,hn,p,hp,pn,pp,base,dist,valid,ok,top,large,
    v,hv,q,hq,clean,inj,good,free,retain,under,caps⟩ :=
    all_cutoffs_large_record_cleaning half two pr big
  have pos := pn.trans_le hn
  have area : 13*r^6*w^6 ≤ p*n := large.trans (calc
    _ ≤ ∑ _i : Fin p, n := by
      apply sum_le_sum
      intro i _
      rw [← List.toFinset_card_of_nodup (valid i).2]
      simpa using card_le_univ (base i).toFinset
    _ = _ := by simp [sum_const,smul_eq_mul])
  have width := Nat.le_of_mul_le_mul_right (area.trans (Nat.mul_le_mul_left p hn)) pos
  have height := Nat.le_of_mul_le_mul_right
    (area.trans ((Nat.mul_le_mul_right n hp).trans_eq (mul_comm _ _))) pos
  refine ⟨n,hn,p,hp,height,width,v,hv,q,hq,clean,inj,good,free,caps,?_⟩
  intro N P nlo nhi plo phi
  obtain ⟨paths,d,s,a,m⟩ := two_copy_literal_extension base dist (fun i => (valid i).1)
    (fun i => (valid i).2) ok nlo plo phi
  refine ⟨⟨paths,d,s,a,large.trans m,under.trans m⟩,?_⟩
  intro other simple allowed
  rw [mul_assoc 6]
  exact (six_rectangle_mass_bound top nhi phi other simple allowed).trans (Nat.mul_le_mul_left 6 retain)

end OnlineReachabilityPreservers
