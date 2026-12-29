import Sampler13
namespace LightEFTSpanners.NativeWeighted.Layers.Exact
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m N q b f : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)}
variable {w : Fin m → ℝ≥0} {A H B : Ids m} {d : Rows n m} {T : Fin (q+1) → Ids m}

def zeros (d : Rows n m) : Rows n m := ⟨d.x,d.y,fun _ => 0⟩
theorem zrep (hd : Represents d G w A b) : Represents (zeros d) G (fun _ => 0) A 1 :=
  ⟨hd.link,hd.distinct,fun _ _ => by simp [zeros],fun _ _ => by change Fits 1 0;unfold Fits;decide,by decide⟩

def reduce (d : Rows n m) (x : ℕ) (B : Ids m) : List (Fin m) → Ids m × ℕ :=
  List.rec (B,0) fun e _ z =>
    if e ∈ z.1 then
      let C := z.1.erase e
      (if ((zeros d).testId 0 1 C e).1 then C else z.1,
       z.2 + Sampler.queryCharge (zeros d) 0 1 x C e ∅ ∅)
    else z

def Bridges (G : Graph (Fin n) (Fin m)) (B : Ids m) (l : List (Fin m)) :=
  ∀ e ∈ l, e ∈ B → ∀ u v : G.vertexSet, G.IsLink e u.val v.val → ¬ NativeReach G (B.erase e) u v

theorem bridges_mono {l : List (Fin m)} (h : Bridges G B l) (hs : H ⊆ B) : Bridges G H l :=
  fun e he hh u v hl hr => h e he (hs hh) u v hl (hr.mono (erase_subset_erase e hs))

set_option maxHeartbeats 1000000 in
theorem reduce_spec (hd : Represents d G w A b) (hs : B ⊆ A)
    {x : ℕ} (hn : n+1 ≤ x) (hm : m+1 ≤ x) (l : List (Fin m)) :
    let y := reduce d x B l
    NativeSpans G B y.1 ∧ Bridges G y.1 l ∧ y.2 ≤ l.length*Sampler.capTest x := by
  induction l with
  | nil => exact ⟨⟨Subset.rfl,fun _ _ h => h⟩,by simp [Bridges],by simp [reduce]⟩
  | cons e l ih =>
    let z := reduce d x B l
    obtain ⟨hsp,hbr,hc⟩ := ih
    change NativeSpans G B z.1 at hsp
    change Bridges G z.1 l at hbr
    change z.2 ≤ _ at hc
    rw [List.length_cons,add_mul,one_mul]
    have heq : reduce d x B (e::l) =
        if e ∈ z.1 then
          (if ((zeros d).testId 0 1 (z.1.erase e) e).1 then z.1.erase e else z.1,
           z.2 + Sampler.queryCharge (zeros d) 0 1 x (z.1.erase e) e ∅ ∅)
        else z := rfl
    rw [heq]
    by_cases he : e ∈ z.1
    · rw [ite_eq_left he]
      have ha := hs (hsp.1 he)
      have hsub := (erase_subset e z.1).trans (hsp.1.trans hs)
      have ht := (Rows.testId_spec (t:=0) (zrep hd) hsub ha (r:=0) (by unfold Fits;decide) (by simp)).1
      have hc' := Sampler.query_cost (t:=0) (zrep hd) (r:=0) (by unfold Fits;decide) (by simp)
        ha hsub (empty_subset _) hn hm (by omega) ∅
      refine ⟨?_,?_,Nat.add_le_add hc hc'⟩
      · dsimp only
        split
        · rename_i h
          have hlink := hd.link e ha
          obtain ⟨r,_⟩ := ht.mp h ∅ (empty_subset _) (by simp)
            ⟨_,hlink.left_mem⟩ ⟨_,hlink.right_mem⟩ hlink
          exact ⟨(erase_subset _ _).trans hsp.1, fun u v hr =>
            native_reach_replace_edge hlink ⟨r⟩ Subset.rfl (hsp.2 u v hr)⟩
        · exact hsp
      · dsimp only
        split
        · intro j hj hmem
          rcases List.mem_cons.mp hj with rfl|h
          · exact (notMem_erase _ _ hmem).elim
          · exact bridges_mono hbr (erase_subset _ _) j h hmem
        · rename_i h
          intro j hj hmem u v hl hp
          rcases List.mem_cons.mp hj with rfl|hm'
          · apply h
            apply ht.mpr
            intro F _ hf a c hac
            rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hf)]
            obtain ⟨r⟩ := hp.same_link hl hac
            exact ⟨r,by rw [r.weight_zero_of_edges _ (fun _ _ => rfl)];exact zero_le⟩
          · exact hbr j hm' hmem u v hl hp
    · rw [ite_eq_right he]
      refine ⟨hsp,?_,hc.trans (Nat.le_add_right _ _)⟩
      intro j hj hmem
      rcases List.mem_cons.mp hj with rfl|h
      · exact (he hmem).elim
      · exact hbr j h hmem

end LightEFTSpanners.NativeWeighted.Layers.Exact
