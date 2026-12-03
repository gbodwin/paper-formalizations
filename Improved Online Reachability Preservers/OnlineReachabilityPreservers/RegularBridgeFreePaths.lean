import Mathlib.Data.Fintype.Perm
import OnlineReachabilityPreservers.HighGirthSupportTemplate
import OnlineReachabilityPreservers.ReducedWordIncidenceGirth

/-! Finite regular path families with an arbitrarily prescribed full-bridge cutoff. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- The regular construction also has a large ambient budget and
incidence girth beyond twice the prescribed cutoff plus four. -/
theorem exists_regular_fullFree_path_family_with_incidence_girth (width cutoff : ℕ) (large : 2≤width) :
    ∃ n : ℕ, 0<n ∧ Nat.factorial width≤n ∧ ∃ paths : Fin n → List (Fin n),
      Function.Injective paths ∧ (∀ i, paths i≠[] ∧ (paths i).Nodup) ∧
      BridgeFree (Before paths) cutoff ∧ (∀ i, (paths i).length=width) ∧
      (∀ v, (occurrences (fun i => (paths i).toFinset) v).card=width) ∧
      ((2*cutoff+4:ℕ):ℕ∞)<(pathIncidenceGraph paths).egirth := by
  classical
  let radius := 2*cutoff+4
  have positive : 0<radius := by dsimp [radius]; omega
  let P := ReducedWordGroup width radius
  let _ : Fintype (ReducedWordBall width radius) := Fintype.ofFinite _
  let _ : Fintype P := inferInstanceAs (Fintype (Equiv.Perm (ReducedWordBall width radius)))
  let n := Fintype.card P
  have nPos : 0<n := Fintype.card_pos_iff.mpr ⟨1⟩
  let labels : P ≃ Fin n := Fintype.equivFin P
  let paths (g : Fin n) : List (Fin n) := (reducedWordSupport (labels.symm g)).map labels
  let embed (g : Fin n) : Fin width ↪ Fin n :=
    (reducedWordSupportEmbedding positive (labels.symm g)).trans labels.toEmbedding
  have covered (g : Fin n) (x : Fin width) : embed g x∈paths g :=
    List.mem_map.mpr ⟨_,reducedWordSupportEmbedding_mem positive (labels.symm g) x,rfl⟩
  have supportIso : (pathIncidenceGraph paths) ≃g
      (pathIncidenceGraph (reducedWordSupport (size := width) (limit := radius))) :=
    { toEquiv := Equiv.sumCongr labels.symm labels.symm
      map_rel_iff' := by
        intro a b
        cases a <;> cases b <;> simp [pathIncidenceGraph,paths,List.mem_map]
        all_goals
          constructor
          · intro on
            exact ⟨_,on,labels.apply_symm_apply _⟩
          · rintro ⟨point,on,image⟩
            exact (show point=_ by simpa only [Equiv.symm_apply_apply] using congrArg labels.symm image) ▸ on }
  have girth : (radius:ℕ∞)<(pathIncidenceGraph paths).egirth := by
    rw [supportIso.egirth_eq]
    exact reducedWordSupport_egirth _ _
  have length (i : Fin n) : (paths i).length=width := by simp [paths,reducedWordSupport]
  have formula (i : Fin n) : (List.finRange width).map (embed i)=paths i := by
    simp [paths,embed,reducedWordSupport,reducedWordSupportEmbedding,List.finRange,List.map_ofFn]
    rfl
  have simple (i : Fin n) : (paths i).Nodup := by
    rw [← formula]
    exact (List.nodup_finRange width).map (embed i).injective
  have valid (i : Fin n) : paths i≠[] ∧ (paths i).Nodup :=
    ⟨List.length_pos_iff.mp (by rw [length]; omega),simple i⟩
  have short : (4:ℕ∞)<(pathIncidenceGraph paths).egirth :=
    (show (4:ℕ∞)≤(radius:ℕ∞) by exact_mod_cast (show 4≤radius by dsimp [radius]; omega)).trans_lt girth
  have distinct : Function.Injective paths := by
    intro i j same
    by_contra! apart
    let left : Fin width := ⟨0,by omega⟩
    let right : Fin width := ⟨1,by omega⟩
    have l := covered i left
    have r := covered i right
    have equal := pathIncidenceGraph_unique_intersections_of_egirth short apart l (same ▸ l) r (same ▸ r)
    have impossible := congrArg Fin.val ((embed i).injective equal)
    simp [left,right] at impossible
  let template : Fin 1 → List (Fin width) := fun _ => List.finRange width
  have templateFree : BridgeFree (Before template) cutoff := by
    intro d _
    exact ⟨fun bridge => bridge.river_ne_arc 0 (Subsingleton.elim _ _)⟩
  have girthEnough : ((2*cutoff:ℕ):ℕ∞)<(pathIncidenceGraph paths).egirth :=
    (show ((2*cutoff:ℕ):ℕ∞)≤(radius:ℕ∞) by exact_mod_cast (show 2*cutoff≤radius by dsimp [radius]; omega)).trans_lt girth
  let _ : Nonempty (Fin width) := ⟨⟨0,by omega⟩⟩
  have templateAllowed := supportTemplateRows_fullFree template embed paths (fun _ => List.nodup_finRange width)
    templateFree covered girthEnough
  let label (i : Fin n) : Fin (n*1) := finProdFinEquiv (i,0)
  have sameRows (i : Fin n) : supportTemplateRows template embed (label i)=paths i := by
    unfold supportTemplateRows label
    simp only [Equiv.symm_apply_apply,template]
    exact formula i
  have labelInj : Function.Injective label := fun _ _ equal => congrArg Prod.fst (finProdFinEquiv.injective equal)
  have free : BridgeFree (Before paths) cutoff := by
    intro d bound
    refine ⟨fun bridge => (templateAllowed bound).false (bridge.mapPaths label labelInj ?_)⟩
    intro i x y step
    change Before (fun j => supportTemplateRows template embed (label j)) i x y
    rw [show (fun j => supportTemplateRows template embed (label j))=paths from funext sameRows]
    exact step
  have reverse (a b : P) (present : a∈reducedWordSupport b) : b∈reducedWordSupport a := by
    obtain ⟨i,equal⟩ := List.mem_ofFn.mp present
    refine List.mem_ofFn.mpr ⟨i,?_⟩
    change reducedWordPermutation i*a=b
    rw [← equal,← mul_assoc,reducedWordPermutation_square,one_mul]
  have symmetric (i v : Fin n) (present : v∈paths i) : i∈paths v := by
    obtain ⟨a,on,eq⟩ := List.mem_map.mp present
    have labelEq : a=labels.symm v := by simpa only [Equiv.symm_apply_apply] using congrArg labels.symm eq
    subst a
    exact List.mem_map.mpr ⟨labels.symm i,reverse _ _ on,labels.apply_symm_apply _⟩
  have regular (v : Fin n) : (occurrences (fun i => (paths i).toFinset) v).card=width := by
    have equal : occurrences (fun i => (paths i).toFinset) v=(paths v).toFinset := by
      ext i
      simp only [mem_occurrences,List.mem_toFinset]
      exact ⟨symmetric i v,symmetric v i⟩
    rw [equal,List.toFinset_card_of_nodup (simple v),length]
  let singleton (i : Fin width) : ReducedWordBall width radius :=
    ⟨[i],by simpa using (Nat.succ_le_of_lt positive),by simp⟩
  have singleInjective : Function.Injective singleton := by
    intro a b same
    have values : [a]=[b] := congrArg Subtype.val same
    simpa using values
  have ballSize : width≤Fintype.card (ReducedWordBall width radius) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective singleton singleInjective
  have enough : Nat.factorial width≤n := by
    change Nat.factorial width≤Fintype.card (Equiv.Perm (ReducedWordBall width radius))
    rw [Fintype.card_perm]
    exact Nat.factorial_le ballSize
  exact ⟨n,nPos,enough,paths,distinct,valid,free,length,regular,girth⟩

/-- For any prescribed width at least two and any finite cutoff,
there is a simple distinct nonempty family with equally many vertices
and rows, every row of that width and every vertex of that degree. -/
theorem exists_regular_fullFree_path_family (width cutoff : ℕ) (large : 2≤width) :
    ∃ n : ℕ, 0<n ∧ ∃ paths : Fin n → List (Fin n),
      Function.Injective paths ∧ (∀ i, paths i≠[] ∧ (paths i).Nodup) ∧
      BridgeFree (Before paths) cutoff ∧ (∀ i, (paths i).length=width) ∧
      ∀ v, (occurrences (fun i => (paths i).toFinset) v).card=width := by
  obtain ⟨n,positive,_,paths,distinct,valid,free,length,regular,_⟩ :=
    exists_regular_fullFree_path_family_with_incidence_girth width cutoff large
  exact ⟨n,positive,paths,distinct,valid,free,length,regular⟩

end OnlineReachabilityPreservers
