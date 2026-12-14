import OnlineReachabilityPreservers.OrderedLength
import OnlineReachabilityPreservers.DetourTerminal
import OnlineReachabilityPreservers.SpanReserve

/-! One dichotomy on any subset of incidences. Either a large part
has no short active return, or a large part has a reserved route
per point using only newly discarded paths and hidden vertices. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.FixedReturn
open Finset Detour OnlineReachabilityPreservers.Span
variable {n p W r : ℕ} {rows : Fin p → List (Fin n)} {T U : Fin p → Finset (Fin n)}

def Seen (T : Fin p → Finset (Fin n)) (x : Fin n) : Prop := ∃ i, x ∈ T i

def Quiet (rows : Fin p → List (Fin n)) (W r : ℕ) (T : Fin p → Finset (Fin n)) : Prop :=
  ∀ i x, x ∈ T i → ¬ ActiveCross rows W T i x r

def Stock (rows : Fin p → List (Fin n)) (W r : ℕ) (U T : Fin p → Finset (Fin n)) : Prop :=
  ∀ i x, x ∈ T i → ∃ y a, Guarded rows (fun _ v => ¬ Seen T v) x y a ∧
    a.Nodup ∧ a.length ≤ r ∧ y ∈ rows i ∧ block rows W i y < block rows W i x ∧
    ∀ j ∈ a, (U j).Nonempty ∧ T j = ∅

def cost (r : ℕ) := 2 * (4*r) * (4*r)

theorem split (rows : Fin p → List (Fin n)) (W : ℕ) (pos : 0 < r)
    (U : Fin p → Finset (Fin n)) :
    ∃ T, (∀ i, T i ⊆ U i) ∧ (∑ i, (U i).card) ≤ cost r * ∑ i, (T i).card ∧
      (Quiet rows W r T ∨ Stock rows W r U T) := by
  classical
  let A i := (U i).filter fun x => ActiveCross rows W U i x r
  let B i := U i \ A i
  have sub (i) : A i ⊆ U i := filter_subset ..
  have tally : (∑ i, (B i).card) + (∑ i, (A i).card) = ∑ i, (U i).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => card_sdiff_add_card_eq_card (sub i)
  by_cases few : (∑ i, (A i).card) ≤ ∑ i, (B i).card
  · have incl (i) : B i ⊆ U i := sdiff_subset
    refine ⟨B,incl,?_,.inl ?_⟩
    · have h : (∑ i, (U i).card) ≤ 2*∑ i, (B i).card := by omega
      exact h.trans (Nat.mul_le_mul_right _ (by unfold cost; nlinarith))
    intro i x hx active
    obtain ⟨on,miss⟩ := mem_sdiff.mp hx
    exact miss (mem_filter.mpr ⟨on,active.mono incl⟩)
  have take (i) (x : Fin n) : ∃ (y : Fin n) (a : List (Fin p)) (S : Finset (Fin n)),
      i ∉ a ∧ a.length ≤ r ∧ x ∉ S ∧ S.card ≤ r ∧
      (x ∈ A i → Guarded rows (fun _ v => v ∈ S) x y a ∧ a.Nodup ∧ y ∈ rows i ∧
        block rows W i y < block rows W i x ∧ ∀ j ∈ a, (U j).Nonempty) := by
    by_cases hx : x ∈ A i
    · obtain ⟨y,b,path,nd,off,len,on,lt,live⟩ := (mem_filter.mp hx).2
      obtain ⟨a,S,part,absent,small,trail⟩ := path.reserve_vertices
      exact ⟨y,a,S,fun m => off (part.subset m),part.length_le.trans len,absent,
        small.trans len,fun _ => ⟨trail,part.nodup nd,on,lt,fun j m => live j (part.subset m)⟩⟩
    exact ⟨x,[],∅,by simp,by simp,by simp,by simp,fun h => (hx h).elim⟩
  choose y a S spec using take
  obtain ⟨first,inside,charge,cut⟩ := cut_incidence Prod.fst (fun i => (A i).nodup_toList)
    pos (fun e => (a e.1 e.2).toFinset) (fun e m => (spec e.1 e.2).1 (List.mem_toFinset.mp m))
    (fun e => (List.toFinset_card_le _).trans (spec e.1 e.2).2.1)
  obtain ⟨kept,part,mass,hide⟩ := cut_incidence Prod.snd
    (fun i => (inside i).nodup (nodup_toList _)) pos (fun e => S e.1 e.2)
    (fun e => (spec e.1 e.2).2.2.1) (fun e => (spec e.1 e.2).2.2.2.1)
  let T i := (kept i).toFinset
  have on (i) {x} (hx : x ∈ T i) : x ∈ first i := (part i).subset (List.mem_toFinset.mp hx)
  have here (i) {x} (hx : x ∈ T i) : x ∈ A i := mem_toList.mp ((inside i).subset (on i hx))
  refine ⟨T,fun i _ h => sub i (here i h),?_,.inr ?_⟩
  · simp only [length_toList] at charge
    simp only [T,List.toFinset_card_of_nodup ((part _).nodup ((inside _).nodup (nodup_toList _)))]
    rw [cost,mul_assoc _ (4*r),mul_assoc 2]
    exact le_trans (show (∑ i, (U i).card) ≤ 2*∑ i, (A i).card by omega)
      (Nat.mul_le_mul_left _ (charge.trans (Nat.mul_le_mul_left _ mass)))
  intro i x hx
  obtain ⟨path,nd,mem,lt,live⟩ := (spec i x).2.2.2.2 (here i hx)
  refine ⟨_,_,path.mono (fun {_ _ _} h => h) ?_,nd,(spec i x).2.1,mem,lt,?_⟩
  · rintro _ v hv ⟨j,hj⟩
    exact hide i x (List.mem_toFinset.mp hx) j v (List.mem_toFinset.mp hj) hv
  intro j m
  exact ⟨live j m,eq_empty_iff_forall_notMem.mpr fun z hz =>
    cut i x (on i hx) j z (on j hz) (List.mem_toFinset.mpr m)⟩

end OnlineReachabilityPreservers.FixedReturn
