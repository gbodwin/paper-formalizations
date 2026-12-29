import PartialEFT.Greedy

namespace PartialEFT.Graph
open Finset
variable {V E : Type} [LinearOrder E] {G : Graph V E} {H : Finset E}
  {B : Finset (E × E)} {s t : V} {p a b : List E} {e : E} {k f : ℕ}

def Peak (p : List E) (e : E) := e ∈ p ∧ ∀ d ∈ p, d ≤ e

theorem peak_exists (hp : p ≠ []) : ∃ e, Peak p e := by
  have h : p.toFinset.Nonempty := by simpa using hp
  exact ⟨_,List.mem_toFinset.mp (max'_mem _ h), fun d hd =>
    le_max' _ _ (List.mem_toFinset.mpr hd)⟩

theorem Peak.parts (peak : Peak (a ++ e :: b) e) (trail : (a ++ e :: b).Nodup) :
    ∀ d ∈ a ++ b, d < e := by
  simp only [List.nodup_append,List.nodup_cons] at trail
  intro d hd
  simp only [List.mem_append] at hd
  refine lt_of_le_of_ne (peak.2 _ (by simp; tauto)) ?_
  rintro rfl
  exact hd.elim (fun z => trail.2.2 _ z _ (by simp) rfl) trail.2.1.1

theorem Peak.odd (peak : Peak (a ++ e :: b) e) (alt : Alt (a ++ e :: b))
    (len : 2 ≤ (a ++ e :: b).length) : a.length % 2 = 1 := by
  by_contra! h
  have even : a.length % 2 = 0 := by omega
  cases b with
  | cons d b =>
    exact (alt a e d b rfl).1 even |>.not_ge (peak.2 d (by simp))
  | nil =>
    have ha : a ≠ [] := by rintro rfl; simp at len
    obtain ⟨u,d,rfl⟩ : ∃ u d, a = u ++ [d] := ⟨_,_,(List.dropLast_append_getLast ha).symm⟩
    simp only [List.length_append,List.length_singleton] at even
    exact ((alt u d e [] (by simp)).2 (by omega)).not_ge (peak.2 d (by simp))

theorem Good.parts (h : G.Good H B s t (a ++ e :: b)) (odd : a.length % 2 = 1) :
    ∃ u v, G.Link e u v ∧ G.Good H B s u a ∧ G.Good H B v t b := by
  obtain ⟨u,v,l,i,j⟩ := h.walk.pivot
  have m : ∀ d ∈ a, d ∈ a ++ e :: b := fun d hd => by simp [hd]
  have n : ∀ d ∈ b, d ∈ a ++ e :: b := fun d hd => by simp [hd]
  obtain ⟨x,y,_⟩ := List.nodup_append.mp h.trail
  refine ⟨u,v,i,⟨l,fun d z => h.edges _ (m d z),x,
    fun d z c w => h.free _ (m d z) _ (m c w),?_⟩,
    ⟨j,fun d z => h.edges _ (n d z),(List.nodup_cons.mp y).2,
    fun d z c w => h.free _ (n d z) _ (n c w),?_⟩⟩
  · rintro p d c q rfl
    exact h.alt p d c (q ++ e :: b) (by simp)
  · rintro p d c q rfl
    have z := h.alt (a ++ e :: p) d c q (by simp)
    simp only [List.length_append,List.length_cons] at z
    exact ⟨fun w => z.1 (by omega), fun w => z.2 (by omega)⟩

def fathers (B : Finset (E × E)) (d : E) :=
  (B.filter (fun z => z.2 = d)).image Prod.fst

def Local (H : Finset E) (B : Finset (E × E)) (f : ℕ) :=
  ∀ d ∈ H, (fathers B d).card ≤ f

def Candidate (G : Graph V E) (H : Finset E) (B : Finset (E × E))
    (s t : V) (k : ℕ) (e : E) : Prop :=
  ∃ p, G.Walk s t p ∧ (∀ d ∈ p, d ∈ H) ∧ p.Nodup ∧ Free B p ∧ p.length ≤ k ∧ Peak p e

theorem union_bound {I X : Type} [DecidableEq X] (S : Finset I) (T : I → Finset X)
    (n : ℕ) (h : ∀ i ∈ S, (T i).card ≤ n) : (S.biUnion T).card ≤ S.card * n :=
  card_biUnion_le.trans (by simpa [smul_eq_mul] using sum_le_card_nsmul S _ n h)

/-- Lemma 4.5. It suffices to charge each strictly larger maximum to the
edges on one witness with the smallest possible maximum. -/
theorem lemma45 (strong : G.Strong H B (2*k)) (loc : Local H B f) (s t : V) :
    ∃ M : Finset E, M.card ≤ k*f+1 ∧ ∀ e, G.Candidate H B s t k e → e ∈ M := by
  classical
  let S := H.filter (G.Candidate H B s t k)
  have sub : ∀ d, G.Candidate H B s t k d → d ∈ S := by
    intro d hd
    refine mem_filter.mpr ⟨?_,hd⟩
    obtain ⟨_,_,h,_,_,_,m,_⟩ := hd
    exact h d m
  by_cases z : S.Nonempty
  · let d := S.min' z
    obtain ⟨p,w,edges,_,_,len,peak⟩ := (mem_filter.mp (S.min'_mem z)).2
    refine ⟨insert d (p.toFinset.biUnion (fathers B)),(card_insert_le _ _).trans
      (Nat.add_le_add_right ((union_bound _ _ f (fun x hx =>
        loc _ (edges x (List.mem_toFinset.mp hx)))).trans
        (Nat.mul_le_mul_right f ((List.toFinset_card_le _).trans len))) _),?_⟩
    intro e he
    by_cases eq : e = d
    · exact mem_insert.mpr (.inl eq)
    have lt : d < e := lt_of_le_of_ne (min'_le S _ (sub e he)) (Ne.symm eq)
    obtain ⟨q,i,j,n,u,l,m⟩ := he
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp m.1
    obtain ⟨x,y,wa,link,wb⟩ := i.pivot
    have walk := (wa.rev.append w).append wb.rev
    have bound : (a.reverse ++ p ++ b.reverse).length < 2*k := by
      simp only [List.length_append,List.length_cons,List.length_reverse] at l ⊢
      omega
    have hp : ∀ c ∈ a.reverse ++ p ++ b.reverse, c ∈ H ∧ c < e := by
      intro c hc
      simp only [List.mem_append,List.mem_reverse] at hc
      by_cases cp : c ∈ p
      · exact ⟨edges c cp,lt_of_le_of_lt (peak.2 c cp) lt⟩
      exact ⟨j c (by simp; tauto), m.parts n c (by simp; tauto)⟩
    obtain ⟨c,hc,bc⟩ := strong.detour (j e m.1) link walk bound hp
    have cp : c ∈ p := by
      by_contra h
      simp only [List.mem_append,List.mem_reverse] at hc
      exact u e m.1 c (by simp; tauto) bc
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨c,List.mem_toFinset.mpr cp,
      mem_image.mpr ⟨(e,c),mem_filter.mpr ⟨bc,rfl⟩,rfl⟩⟩))
  · exact ⟨∅,by simp,fun e h => (z ⟨e,sub e h⟩).elim⟩

end PartialEFT.Graph
