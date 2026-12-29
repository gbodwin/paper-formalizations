import ShortcutComm.Initial
import ShortcutComm.Trace
import ShortcutComm.Connectors

/-! Deterministic part of Lemma 8. The initial graph and the two witness
sets are fixed before the samples. A sampled vertex in the prefix and
a sampled cover path meeting the suffix give the required shortcut. -/

namespace ShortcutComm
namespace Hops
open Initial Connectors
noncomputable section

variable {V : Type} [DecidableEq V] {x y z : V} {G F : Graph V}
  {p : List V} {Q : List (List V)} {D a b k : ℕ} {f : ℕ → V}

def meets (Q : List (List V)) (S : Finset V) : Finset (List V) :=
  Q.toFinset.filter fun p => (S ∩ p.toFinset).Nonempty

theorem mem_meets {S : Finset V} :
    p ∈ meets Q S ↔ p ∈ Q ∧ ∃ x ∈ S, x ∈ p := by
  simp [meets, Finset.Nonempty]

theorem meets_sub (Q : List (List V)) (S : Finset V) : meets Q S ⊆ Q.toFinset :=
  Finset.filter_subset _ _

/-- A shortest path meets one two-hop chain in at most three vertices. -/
theorem at_most_three (h : Shortest F x y k f) (hb : a+b ≤ k+1)
    (hp : ∀ u ∈ p, ∀ v ∈ p, Reach F u v → Within F 2 u v) :
    (window f a b ∩ p.toFinset).card ≤ 3 := by
  classical
  by_cases he : ∃ i, i ≤ k ∧ f i ∈ p
  · let m := Nat.find he
    have hm : m ≤ k ∧ f m ∈ p := Nat.find_spec he
    have inc : window f a b ∩ p.toFinset ⊆ window f m 3 := by
      intro z hz
      obtain ⟨ha,hz⟩ := Finset.mem_inter.mp hz
      obtain ⟨j,_,hj,heq⟩ := mem_window.mp ha
      subst z
      have hjp := List.mem_toFinset.mp hz
      have hjk : j ≤ k := by omega
      have hmin : m ≤ j := Nat.find_min' he ⟨hjk,hjp⟩
      have hw := hp _ hm.2 _ hjp (h.segment hmin hjk).reach
      have hd := h.distance hm.1 hjk hw
      exact mem_window.mpr ⟨j,hmin,by omega,rfl⟩
    exact le_trans (Finset.card_le_card inc)
      (le_trans Finset.card_image_le (le_of_eq (Finset.card_range 3)))
  · have hem : window f a b ∩ p.toFinset = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨ha,hz⟩ := Finset.mem_inter.mp hz
      obtain ⟨j,_,hj,heq⟩ := mem_window.mp ha
      exact he ⟨j,by omega,heq.symm ▸ List.mem_toFinset.mp hz⟩
    simp [hem]

theorem count_hits (S : Finset V)
    (ht : ∀ p ∈ Q, (S ∩ p.toFinset).card ≤ 3) :
    (S ∩ Cover.pathSet Q).card ≤ (meets Q S).card * 3 := by
  have bound (P : Finset (List V)) (hi : P ⊆ meets Q S) :
      (P.biUnion fun p => S ∩ p.toFinset).card ≤ P.card * 3 := by
    induction P using Finset.induction_on with
    | empty => simp
    | @insert p P hnot ih =>
      rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hnot,Nat.succ_mul,Nat.add_comm]
      have hp := (mem_meets.mp (hi (Finset.mem_insert_self p P))).1
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add (ht p hp)
        (ih (Finset.Subset.trans (Finset.subset_insert _ _) hi)))
  refine le_trans (Finset.card_le_card ?_) (bound _ (Finset.Subset.refl _))
  intro z hz
  obtain ⟨hs,hq⟩ := Finset.mem_inter.mp hz
  obtain ⟨p,hp,hz⟩ := Cover.mem_pathSet.mp hq
  exact Finset.mem_biUnion.mpr ⟨p,mem_meets.mpr ⟨hp,z,hs,hz⟩,
    Finset.mem_inter.mpr ⟨hs,List.mem_toFinset.mpr hz⟩⟩

def span (D : ℕ) := D - D/8 - 2

def front (f : ℕ → V) (D : ℕ) := window f 0 (D/8)

def back (f : ℕ → V) (k D : ℕ) := window f (k - span D) (span D + 1)

variable [Fintype V]

def base (G : Graph V) (Q : List (List V)) := G ⊔ rel (H₀ Q)

theorem base_sound (hg : DAG G) (hc : Cover.Result G D ∅ Q) : base G Q ≤ Reach G :=
  sup_le (fun _ _ e => Reach.edge e) (fun u v e => ((spec hg hc).1 u v e).2)

theorem sizes (hg : DAG G) (hc : Cover.Result G D ∅ Q) (hD : 8 ≤ D)
    (h : Shortest (base G Q) x y k f) (hk : D < k) :
    D ≤ 16 * (front f D).card ∧ D ≤ 12 * (meets Q (back f k D)).card := by
  have hs : span D = D - D/8 - 2 := rfl
  have hb : k - span D + (span D + 1) ≤ k+1 := by omega
  have hsize : (back f k D).card = span D + 1 := h.window_card hb
  have hmiss : 2 * (back f k D \ Cover.pathSet Q).card < D :=
    h.uncovered (base_sound hg hc) hc hb
  have ht (p) (hp : p ∈ Q) : (back f k D ∩ p.toFinset).card ≤ 3 := by
    apply at_most_three h hb
    intro u hu v hv w
    exact ((spec hg hc).2.2.2 p hp u hu v hv (w.lift (base_sound hg hc))).mono le_sup_right
  have hi := count_hits (back f k D) ht
  have hall := Finset.card_sdiff_add_card_inter (back f k D) (Cover.pathSet Q)
  unfold front
  rw [h.window_card (by omega)]
  omega

theorem shortcut (hg : DAG G) (hc : Cover.Result G D ∅ Q) (hD : 8 ≤ D)
    (h : Shortest (base G Q) x y k f) (hk : D < k)
    {P : List (List V)} {R : Finset V} {T : Graph V} (ht : Data G P T)
    {r : V} (hr : r ∈ R) (hf : r ∈ front f D)
    (hp : p ∈ P) (hb : p ∈ meets Q (back f k D)) :
    Within (base G Q ⊔ rel (edges T R P)) D x y := by
  obtain ⟨hpQ,z,hz,hzp⟩ := mem_meets.mp hb
  obtain ⟨i,_,hi,hi'⟩ := mem_window.mp hf
  obtain ⟨j,hj,hj',he⟩ := mem_window.mp hz
  subst r
  subst z
  have hs : span D = D - D/8 - 2 := rfl
  have ij : i ≤ j := by omega
  have jk : j ≤ k := by omega
  have w := (h.segment ij jk).reach.lift (base_sound hg hc)
  obtain ⟨v,hvp,wc,wv⟩ := ht.covers hr hp (hc.paths p hpQ).chain hzp w
  have w₂ := (spec hg hc).2.2.2 p hpQ v hvp _ hzp wv
  have pre := (h.pref (i := i) (by omega)).within le_rfl
  have suf := (h.suff jk).within le_rfl
  have w₁ : Within (base G Q ⊔ rel (edges T R P)) i x (f i) := pre.mono le_sup_left
  have w₃ : Within (base G Q ⊔ rel (edges T R P)) 2 v (f j) :=
    w₂.mono (le_trans le_sup_right le_sup_left)
  exact (((w₁.append (wc.mono le_sup_right)).append w₃).append
    (suf.mono le_sup_left)).weaken (by omega)

end
end Hops
end ShortcutComm
