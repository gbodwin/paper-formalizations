import OnlineReachabilityPreservers.EightTagged
import OnlineReachabilityPreservers.FullEightCapacity

/-! Assemble short interleaved groups and trim to the original budgets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightGroup
open Finset MixedBlock
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p M L : ℕ} {rows : Fin p → List (Fin n)} {f : Fin p → Fin n → ℕ}
    {S T : Fin p → Finset (Fin n)} {tag : Tags rows L}

theorem Grouped.output (group : Grouped rows L f S tag)
    (nd : ∀ i, (rows i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (ranked : EightRanked rows f)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (mass : (∑ i, (rows i).length) = M) (width : L = M/p)
    (sub : ∀ i, T i ⊆ S i) (ok : ∀ e, ¬ Nest rows L T tag e)
    (large : M ≤ 10*∑ i, (T i).card) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 8 ∧
      M ≤ (16*(10*(4*30)))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let q (i) := 2*((rows i).length/L)+1
  let J := Σₗ i : Fin p, Fin (q i)
  let parent (j : J) := j.fst
  let parts (i) (k : Fin (q i)) := (rows i).filter fun x => decide (x ∈ T i ∧ tag i x = k)
  let pieces (j : J) := parts j.fst j.snd
  have below (i k) : (parts i k).Sublist (rows i) := List.filter_sublist
  have mem {i k x} : x ∈ parts i k ↔ x ∈ T i ∧ tag i x = k := by
    simp only [parts,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (group.inside i (sub i h.1)),h⟩⟩
  have len (i k) : (parts i k).length = ((T i).filter fun x => tag i x = k).card := by
    have eq : (parts i k).toFinset = (T i).filter fun x => tag i x = k := by
      ext x
      rw [List.mem_toFinset,mem,mem_filter]
    rw [← eq,List.toFinset_card_of_nodup ((below i k).nodup (nd i))]
  have project {j x y} (xy : Before pieces j x y) : Before rows (parent j) x y :=
    listBefore_of_sublist (paths := fun j => rows (parent j)) (cut := pieces)
      (nd _) (below j.fst j.snd) xy
  have apart {a b : J} {x} (ne : a ≠ b) (eq : parent a = parent b)
      (ha : x ∈ pieces a) (hb : x ∈ pieces b) : False := by
    obtain ⟨i,k⟩ := a
    obtain ⟨j,l⟩ := b
    change i = j at eq
    subst j
    have same : k = l := (mem.mp ha).2.symm.trans (mem.mp hb).2
    exact ne (by subst l; rfl)
  have legal : BridgeFree (Before pieces) 8 := by
    refine ranked.split_unless_nested (@unique) safe free (@project) (@apart) ?_ ?_
    · rintro ⟨⟨i,k⟩,⟨j,l⟩,s,t,u,v,ne,eq,st,uv,us,tv,a,b⟩
      change i = j at eq
      subst j
      obtain ⟨hs,ks⟩ := mem.mp st.1
      obtain ⟨ht,kt⟩ := mem.mp st.2.1
      obtain ⟨hu,lu⟩ := mem.mp uv.1
      obtain ⟨hv,lv⟩ := mem.mp uv.2.1
      apply ok {(i,s),(i,t),(i,u),(i,v)}
      refine ⟨?_,i,s,t,u,v,rfl,ks.trans kt.symm,lu.trans lv.symm,?_,us,project st,tv,a,b⟩
      · simp only [insert_subset_iff,singleton_subset_iff,cell_mem]
        exact ⟨hs,ht,hu,hv⟩
      · intro h
        have same : k = l := ks.symm.trans (h.trans lu)
        exact ne (by subst l; rfl)
    · rintro ⟨i,k⟩ ⟨j,l⟩ u x y v ne eq ux yv lo hi
      change i = j at eq
      subst j
      obtain ⟨hu,ku⟩ := mem.mp ux.1
      obtain ⟨hx,kx⟩ := mem.mp ux.2.1
      obtain ⟨hy,ly⟩ := mem.mp yv.1
      have h := group.same i x (sub i hx) u (sub i hu) (kx.trans ku.symm)
      have e : (rows i).idxOf y/L = f i x/L := le_antisymm
        ((Nat.div_le_div_right ((project yv).2.2.le.trans hi)).trans_eq h.symm)
        (Nat.div_le_div_right lo)
      have same : l = k := ly.symm.trans ((group.force i y (sub i hy) x (sub i hx) e).trans kx)
      exact ne (by subst l; rfl)
  have total : (∑ j, (pieces j).length) = ∑ i, (T i).card := by
    rw [Fintype.sum_equiv (ofLex : J ≃ (Σ i : Fin p, Fin (q i))) (fun j => (pieces j).length)
      (fun j => (parts j.fst j.snd).length) (fun _ => rfl),Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [len]
    exact (card_eq_sum_card_fiberwise (f := tag i) (t := univ) (fun _ _ => mem_univ _)).symm
  have room : Fintype.card J * L ≤ 30*∑ j, (pieces j).length := by
    rw [total]
    simp only [J,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin,sum_mul]
    have h : ∀ i, q i * L ≤ 2*(rows i).length + L := by
      intro i
      unfold q
      rw [add_mul,mul_assoc,one_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)) _
    have a := sum_le_sum (s := univ) fun i _ => h i
    rw [sum_add_distrib,← mul_sum,mass,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at a
    have b : p*L ≤ M := by rw [width]; exact Nat.mul_div_le _ _
    omega
  refine fullEight_capacity_trim pieces (fun j => (below _ _).nodup (nd _)) legal hn hp dense long
    width.ge (by decide : 0 < 30) room ?_ (by rw [total]; exact large) ?_
  · intro j
    unfold pieces; rw [len]
    exact (card_le_card (filter_subset_filter _ (sub j.fst))).trans (group.load _ _)
  · rw [total,← mass]
    exact sum_le_sum fun i _ => (card_le_card ((sub i).trans (group.inside i))).trans
      (List.toFinset_card_le _)

end OnlineReachabilityPreservers.EightGroup
