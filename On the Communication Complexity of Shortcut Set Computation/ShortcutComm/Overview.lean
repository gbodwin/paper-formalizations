import ShortcutComm.Shared

/-! §2.1.1. Singleton PathBFS calls are the two BFS passes from one
vertex. Their public union contains only original edges. The good event
works simultaneously for every shortcut set computed on this union. -/

namespace ShortcutComm.Overview
noncomputable section
open Chance Sampling Protocol Connectors

variable {n D t : ℕ} {A B : Input n}

def forest (R : Finset (Fin n)) : Protocol (Input n) (Input n) (Input n) :=
  gather (R.toList.map fun x => [x])

theorem sub (A B : Input n) (R : Finset (Fin n)) : (forest R).out A B ≤ A ⊔ B := by
  unfold forest
  induction R.toList with
  | nil => exact bot_le
  | cons x xs ih =>
    simp only [List.map_cons,gather,out_bind,out_map]
    refine sup_le (le_trans (PathBFS.pathBFS_spec [x] A B).1.sub (sup_le le_rfl ?_)) ih
    rintro a b ⟨l,r,e⟩
    have := congrArg List.length e
    simp at this; omega

theorem through {R : Finset (Fin n)} {a b x : Fin n} (hx : x ∈ R)
    (ha : Reach (A ⊔ B) a x) (hb : Reach (A ⊔ B) x b) :
    Reach ((forest R).out A B) a b := by
  let P := R.toList.map fun z => [z]
  have data : Data (A ⊔ B) P ((forest R).out A B) := by
    apply gather_spec
    intro p hp
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
    rintro u v ⟨l,r,e⟩
    have := congrArg List.length e
    simp at this; omega
  have hp : [x] ∈ P := List.mem_map.mpr ⟨x,Finset.mem_toList.mpr hx,rfl⟩
  exact (data.incoming [x] hp x List.mem_cons_self a ha).trans
    (data.outgoing [x] hp x List.mem_cons_self b hb)

def draw (n D t : ℕ) := samples (Finset.univ : Finset (Fin n)) D (Upper.amp n t)

theorem bits (A B : Input n) (hd : 1 ≤ D) (hn : D ≤ n)
    {R : Finset (Fin n)} (hr : R ∈ draw n D t) :
    R.card * D ≤ (32 * Upper.amp n t + 1) * n ∧
    (forest R).cost A B * D ≤
      (32 * Upper.amp n t + 1) * 16 * Upper.width n * n^2 := by
  have hcard : R.card * D ≤ (32 * Upper.amp n t + 1) * n := by
    rw [(sample_mem.mp hr).2,Finset.card_univ,Fintype.card_fin,Nat.add_mul,Nat.one_mul]
    exact (size_mul n _ hd).trans (Nat.add_le_add_left hn _)
  have hc := gather_bits (R.toList.map fun x => [x]) A B
  rw [List.length_map,Finset.length_toList,Fintype.card_fin] at hc
  refine ⟨hcard, (Nat.mul_le_mul_right D hc).trans ?_⟩
  rw [Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right _ hcard).trans (le_of_eq (by unfold Upper.width; ring))

def kept (A B : Input n) (D : ℕ) (e : Fin n × Fin n) (R : Finset (Fin n)) : Prop :=
  Reach (A ⊔ B) e.1 e.2 →
    (∃ k < D, Walk (A ⊔ B) e.1 e.2 k) ∨ Reach ((forest R).out A B) e.1 e.2

theorem pair (A B : Input n) (hd : 1 ≤ D) (e : Fin n × Fin n) (t : ℕ) :
    Bound (draw n D t) (kept A B D e) 1 (2^Upper.amp n t) := by
  by_cases he : Reach (A ⊔ B) e.1 e.2
  · obtain ⟨k,f,h⟩ := he.shortest
    by_cases hk : k < D
    · have hw := h.pref (i := k) le_rfl
      rw [h.finish] at hw
      exact sure (fun _ _ _ => Or.inl ⟨k,hk,hw⟩) _ _
    have hw := h.window_card (a := 0) (b := D) (by omega)
    apply (hit Finset.univ (window f 0 D) hd (Finset.subset_univ _)
      (by rw [hw]; omega) (Upper.amp n t)).mono
    rintro R _ ⟨x,hx,hmem⟩ _
    obtain ⟨i,_,hi,rfl⟩ := mem_window.mp hmem
    have hi' : i ≤ k := by omega
    exact Or.inr (through hx (h.pref hi').reach (h.suff hi').reach)
  · exact sure (fun _ _ h => (he h).elim) _ _

theorem transfer (A B : Input n) (hd : 1 ≤ D) (hn : D ≤ n) (t : ℕ) :
    Bound (draw n D t) (fun R =>
      (∀ e, kept A B D e R) ∧
      ∀ H d, Valid ((forest R).out A B) H d → Valid (A ⊔ B) H (max D d)) 1 (n^t) := by
  have hall := forall_finite (kept A B D) (fun e => pair A B hd e t)
  rw [Fintype.card_prod,Fintype.card_fin,Nat.mul_one] at hall
  apply (Upper.shrink_error (t := t) (hd.trans hn) (hall.weaken (Nat.le_mul_of_pos_right _
    (show 0 < 4 by decide)))).mono
  intro R _ h
  refine ⟨h,fun H d hv => ⟨fun x y he => (hv.1 x y he).mono (sub A B R),?_⟩⟩
  intro x y hxy
  rcases h (x,y) hxy with ⟨k,hk,w⟩ | ht
  · exact (w.mono le_sup_left).within (hk.le.trans (le_max_left _ _))
  · exact ((hv.2 x y ht).mono (sup_le_sup (sub A B R) le_rfl)).weaken (le_max_right _ _)

/-- The local black box needs only existence. Theorem 3 applied to a
known graph gives this without adding an external hypothesis. -/
theorem local_sets :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n D : ℕ, 1 ≤ D → D^3 ≤ n →
      ∀ G : Input n, ∃ H : Edges (Fin n), Valid G (rel H) D ∧
        H.card * D^3 ≤ C * (Upper.width n + 1)^2 * n^2 := by
  obtain ⟨C,hC,h⟩ := upper_shared 1
  refine ⟨C,hC,?_⟩
  intro n D hd hn G
  have hdn : D ≤ n := (Nat.le_self_pow (by decide : 3 ≠ 0) D).trans hn
  by_cases hs : n ≤ 1
  · have he : n = 1 := by omega
    have he' : D = 1 := by omega
    refine ⟨Upper.enumerate (Small.report G),by rw [Upper.enumerate_rel]; exact Small.report_valid G hd,?_⟩
    apply le_trans (Nat.mul_le_mul_right _ (Finset.card_le_univ _))
    rw [Fintype.card_prod,Fintype.card_fin,he,he']
    simp only [one_pow,mul_one]
    exact Nat.mul_pos hC (Nat.pow_pos (Nat.succ_pos (Upper.width 1)))
  obtain ⟨S,s,hs',q,hq⟩ := h n D hd hn
  obtain ⟨ha,hb⟩ := hq G G
  rw [sup_idem] at hb
  by_contra! hall
  have he : bad s (fun i => Valid G (rel ((q i).out G G)) D) = s := by
    ext i
    rw [mem_bad]
    exact ⟨And.left,fun hi => ⟨hi,fun hv => (hall _ hv).not_ge (ha i hi).2.1⟩⟩
  unfold Bound at hb
  rw [he,pow_one,one_mul] at hb
  have hlt := Nat.mul_lt_mul_of_pos_right (show 1 < n by omega) (Finset.card_pos.mpr hs')
  rw [one_mul] at hlt
  exact hlt.not_ge hb

/-- The simple upper bound. The postprocessing of each public forest
costs zero additional bits. The black box is fixed before sampling. -/
theorem simple (t : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n D : ℕ, 1 ≤ D → D^3 ≤ n →
      ∃ f : Input n → Edges (Fin n), (draw n D t).Nonempty ∧ ∀ A B : Input n,
        (∀ R ∈ draw n D t, let q := (forest R).map f
          ((q.out A B).card * D^3 ≤ C * (Upper.width n + 1)^2 * n^2) ∧
          q.cost A B * D ≤ (32 * Upper.amp n t + 1) * 16 * Upper.width n * n^2) ∧
        Bound (draw n D t) (fun R => Valid (A ⊔ B) (rel (((forest R).map f).out A B)) D)
          1 (n^t) := by
  obtain ⟨C,hC,h⟩ := local_sets
  refine ⟨C,hC,?_⟩
  intro n D hd hn
  have hdn : D ≤ n := (Nat.le_self_pow (by decide : 3 ≠ 0) D).trans hn
  choose f hf using h n D hd hn
  refine ⟨f,samples_nonempty _ _ _,?_⟩
  intro A B
  constructor
  · intro R hr
    simp only [out_map,cost_map]
    exact ⟨(hf _).2,(bits A B hd hdn hr).2⟩
  · apply (transfer A B hd hdn t).mono
    intro R _ ht
    rw [out_map]
    simpa only [max_self] using ht.2 _ _ (hf _).1

/-- §2.1.2. The reverse-search comparison charges the vertices on
the sampled paths. A PathBFS pass charges just the number of paths.
At n = D³ this gives the displayed D⁵ and D⁴ counts respectively
for the short chains in the comparison. The main protocol needs no
upper bound on the length of an individual sampled chain. -/
theorem comparison {m : ℕ} (A B : Input (D^3)) (P : List (List (Fin (D^3))))
    (hp : P.length ≤ m * D) :
    (gather P).cost A B ≤ 16 * m * Upper.width (D^3) * D^4 ∧
    (∀ R : Finset (Fin (D^3)), R.card ≤ m * D^2 →
      (forest R).cost A B ≤ 16 * m * Upper.width (D^3) * D^5) ∧
    ((∀ p ∈ P, p.length ≤ D) →
      (forest (Cover.pathSet P)).cost A B ≤ 16 * m * Upper.width (D^3) * D^5) := by
  have hroots (R : Finset (Fin (D^3))) (hs : R.card ≤ m * D^2) :
      (forest R).cost A B ≤ 16 * m * Upper.width (D^3) * D^5 := by
    have hc := gather_bits (R.toList.map fun x => [x]) A B
    rw [List.length_map,Finset.length_toList,Fintype.card_fin] at hc
    exact hc.trans ((Nat.mul_le_mul_right _ hs).trans (le_of_eq (by unfold Upper.width; ring)))
  refine ⟨?_,hroots,?_⟩
  · have hc := gather_bits P A B
    rw [Fintype.card_fin] at hc
    exact hc.trans ((Nat.mul_le_mul_right _ hp).trans (le_of_eq (by unfold Upper.width; ring)))
  · intro hl
    apply hroots
    have hlen : P.flatten.length ≤ P.length * D := by
      clear hp
      induction P with
      | nil => simp
      | cons p ps ih =>
        rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
        exact Nat.add_le_add (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
          (hl p List.mem_cons_self)
    exact (List.toFinset_card_le _).trans (hlen.trans
      ((Nat.mul_le_mul_right _ hp).trans (le_of_eq (by ring))))

end
end ShortcutComm.Overview
