import EpicFail.PathBridge
import EpicFail.GeneralOdd

namespace EpicFail.Search
open EpicFail.Cover
variable {V : Type*} [LinearOrder V] {E H J F C : Edges V} {w : Weight V}
  {e : Sym2 V} {k f : ℕ} {L : List (Sym2 V)} {xs : List V}

def ends : Sym2 V → V × V :=
  Sym2.lift ⟨fun a b => (min a b,max a b),by intro a b; dsimp only; rw [min_comm,max_comm]⟩

theorem endpoints_ok (e : Sym2 V) : s((ends e).1,(ends e).2) = e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [ends,Sym2.lift_mk]
    change s(min x y,max x y) = s(x,y)
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,Sym2.eq_swap]

def query (xs : List V) (J : Edges V) (e : Sym2 V) (k : ℕ) :=
  approx J xs (ends e).1 (ends e).2 (2*k-1) k

theorem query_ok (full : ∀ x, x ∈ xs) (simple : ∀ a, s(a,a) ∉ E)
    (he : e ∈ E) (sub : J ⊆ E) (no : e ∉ J) (k : ℕ) :
    query xs J e k ⊆ J ∧ Feasible (Demand J e k) (query xs J e k) ∧
      ∀ O, Feasible (Demand J e k) O → (query xs J e k).card ≤ (2*k-1)*O.card := by
  have ne : (ends e).1 ≠ (ends e).2 := by
    intro eq
    rw [← endpoints_ok e,eq] at he
    exact simple _ he
  have h := cut_guarantee full ne (fun a ha => simple _ (sub ha))
    (by rw [endpoints_ok]; exact no) k
  simp only [endpoints_ok] at h
  exact h

def keep (xs : List V) (k f : ℕ) (J : Edges V) (e : Sym2 V) : Prop :=
  (query xs J e k).card ≤ (2*k-1)*f

/-- Algorithm 2 on the input order, stored with latest edge first. -/
def build (xs : List V) (k f : ℕ) : List (Sym2 V) → Edges V
  | [] => ∅
  | e :: tail =>
    let J := build xs k f tail
    if (query xs J e k).card ≤ (2*k-1)*f then insert e J else J

theorem build_eq (xs : List V) (k f : ℕ) (L : List (Sym2 V)) :
    build xs k f L = run (keep xs k f) L := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    rw [build,run,ih]
    dsimp only [keep]
    split
    · exact (ite_eq_left (by assumption)).symm
    · exact (ite_eq_right (by assumption)).symm

theorem necessary (full : ∀ x, x ∈ xs) (simple : ∀ a, s(a,a) ∉ E)  (he : e ∈ E) (hJ : J ⊆ E) (hne : e ∉ J)
    (hs : ∀ b ∈ J, w b ≤ w e) (bad : Need true E w f (2*k-1) J e) : keep xs k f J e := by
  obtain ⟨F,hF,hsafe,hbad⟩ := bad
  have hf : Feasible (Demand J e k) (J ∩ F) := by
    rintro P d ⟨hP,hnot,hc,hd⟩
    have hh : Hits (insert e P) (J ∩ F) k := by
      refine hits_of_expensive hc (Finset.insert_subset_iff.mpr ⟨he,hP.trans hJ⟩)
        (Finset.mem_insert_self _ _) (hsafe rfl) ?_ ?_ hbad
      · rw [Finset.erase_insert hnot]; exact hP
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl|h
        · exact le_rfl
        · exact hs b (hP h)
    have hsame : insert e P ∩ (J ∩ F) = P ∩ (J ∩ F) := by
      ext b
      simp only [Finset.mem_inter,Finset.mem_insert]
      grind
    unfold Hits at hh
    rw [hsame, Finset.card_insert_of_notMem hnot] at hh
    have hmin := hc.min_size
    rw [Finset.card_insert_of_notMem hnot] at hmin
    omega
  exact ((query_ok full simple he hJ hne k).2.2 _ hf).trans (Nat.mul_le_mul_left _
    ((Finset.card_le_card Finset.inter_subset_right).trans hF.2))

theorem correct (full : ∀ x, x ∈ xs) (simple : ∀ a, s(a,a) ∉ E)
     (hL : L.toFinset = E) (hn : L.Nodup) (hs : Sorted L w)
    (hk : 0 < k) (f : ℕ) : EFT E (run (keep xs k f) L) w f (2*k-1) := by
  have ht : 0 < 2*k-1 := by omega
  have sub : run (keep xs k f) L ⊆ E := hL ▸ run_sub _ _
  intro F hF hf x y
  refine ⟨updated_ge _ _ _ _ _,stretch ht ?_⟩
  intro u v he
  by_cases h : s(u,v) ∈ run (keep xs k f) L
  · rw [updated_eq h]
    exact (direct he).trans (le_mul_of_one_le_left' (Nat.one_le_cast.mpr ht))
  · obtain ⟨he',hsafe⟩ := Finset.mem_sdiff.mp he
    obtain ⟨J,hj,hw,hno⟩ := sorted_skip hn hs (List.mem_toFinset.mp (hL.symm ▸ he')) h
    exact (more_edges hj).trans (le_of_not_gt fun hbad =>
      hno (necessary full simple he' (hj.trans sub) (fun h' => h (hj h')) hw
        ⟨F,⟨hF,hf⟩,fun _ => hsafe,hbad⟩))

theorem blocks (full : ∀ x, x ∈ xs) (simple : ∀ a, s(a,a) ∉ E)
    (hL : L.toFinset = E)  (hn : L.Nodup) (k f : ℕ) :
    let H := run (keep xs k f) L
    ∃ B, Double H (rank L) k B ∧ B.card ≤ (2*k-1)*f * H.card := by
  let H := run (keep xs k f) L
  apply pack_blocks
  intro e he
  let J := prior H (rank L) e
  have hE : H ⊆ E := hL ▸ run_sub _ _
  have hJ : J ⊆ H := Finset.filter_subset _ _
  have no : e ∉ J := fun h => (lt_irrefl _) (Finset.mem_filter.mp h).2
  obtain ⟨hsub,hgood,_⟩ := query_ok full simple (hE he) (hJ.trans hE) no k
  refine ⟨query xs J e k,hsub,inserted hn he,?_⟩
  intro C hC hc hl
  have sub : C.erase e ⊆ J := fun a ha =>
    Finset.mem_filter.mpr ⟨hC (Finset.mem_erase.mp ha).2,hl.2 a ha⟩
  have aux : ∀ d, (d = 1 ∧ (C.erase e).card ≤ 2*k-1) ∨ (d = 2 ∧ (C.erase e).card ≤ k) →
      d ≤ (C ∩ query xs J e k).card := by
    intro d hd
    refine le_trans (hgood (C.erase e) d ⟨sub,Finset.notMem_erase _ _,?_,hd⟩)
      (Finset.card_le_card (Finset.inter_subset_inter (Finset.erase_subset _ _) (Finset.Subset.refl _)))
    rwa [Finset.insert_erase hl.1]
  rw [Finset.card_erase_of_mem hl.1] at aux
  exact ⟨fun h => aux 1 (by omega),fun h => aux 2 (by omega)⟩

end EpicFail.Search
