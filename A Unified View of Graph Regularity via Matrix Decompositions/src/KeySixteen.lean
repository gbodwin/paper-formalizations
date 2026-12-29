import KeyWinner
namespace GraphRegularity.Gate.Key.Finish
open Machine Finset GraphRegularity.Dynamic
variable {n r B : ℕ}
theorem injective {S T : Finset (Fin n)} (h : mask (vs n) S = mask (vs n) T) : S = T := by
  ext i
  have z := List.map_inj_left.mp h i (by simp [vs])
  simpa [mark] using z

theorem sixteen [NeZero n] (g : Fin n → Fin n → Bool) {A : Mat (Fin n)}
    (ha : ∀ p, (graphQ g p:ℝ) = A p)
    (w : DistQ n) {d : Fin n → ℝ} (hw : ∀ i, (w i:ℝ) = d i) (hd : ∀ i, 0 < d i)
    (t : Dynamic.Tree (Fin n)) (hv : Dynamic.Valid t) (ht : nodes t = univ)
    (hh : height t ≤ Nat.clog 2 n)
    (C : Fin r → Cut (Fin n)) (c : Fin r → ℝ) (H : Mat (Fin n)) {ε K mass : ℝ}
    (hε : 0 < ε) (hk : 0 ≤ K) (hm : 0 ≤ mass)
    (he : ∀ p, H p = ∑ i, if inside (C i) p then c i else 0)
    (hc : ∀ i, |c i| * (part d C univ (i,true) * part d C univ (i,false)) ≤ K * mass)
    (herr : ∀ S, |rect (A - full d H) S| ≤ ε*mass/4)
    (h : Input B (Dynamic.grid r n K ε) w) (m b : Bool) :
    let D := Dynamic.grid r n K ε
    let L := (TableRun.build w C D t).1
    let T := victor m b g L
    (Trace.advance (step m b))^[time n r B D] (start C w B D t (graph g)) =
      over C w B D (.done (graph g) (halves m n T.card) (mask (vs n) T)) ∧
    T ∈ L ∧ ∀ S : Finset (Fin n), halves m n S.card → halves m n T.card ∧
      signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) + ε*mass := by
  intro D L T
  refine ⟨execute C m b h t hv g,(optimum C m b g hw hd t hv D).1,?_⟩
  have u := Run.sixteen (vs n) (List.nodup_finRange _) (fullList _) g ha w hw hd t hv ht
    (by simpa using hh) C c H hε hk hm he hc herr m b
  dsimp only at u
  rw [Fintype.card_fin] at u
  obtain ⟨_,X,hx,hy⟩ := u
  have q := Run.complete (vs n) (List.nodup_finRange _) (fullList _) g m b L
  dsimp only at q
  rw [show (vs n).length = n by simp [vs]] at q
  have eq : X = T := injective (Run.State.done.inj (hx.symm.trans q)).2.2
  rw [← eq]
  exact hy
end GraphRegularity.Gate.Key.Finish
