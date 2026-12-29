import TreeLaunch
namespace GraphRegularity.Gate.Balanced.Launch
open Machine Finset Key GraphRegularity.Dynamic
variable {n r B D : ℕ}
def time (n r B D : ℕ) := setup n (Key.width n B) + Route.time n r B D
def start (B D : ℕ) (w : DistQ n) (C : Fin r → Cut (Fin n)) (g : Fin n → Fin n → Bool) :=
  beginWith n r (Key.width n B) (Compact.pack (Buffer.data D w)) (Key.fields C) (Finish.graph g)
theorem optimize [NeZero n] (g : Fin n → Fin n → Bool) (w : DistQ n) (C : Fin r → Cut (Fin n))
    (h : Key.Input B D w) (m b : Bool) :
    let L := (TableRun.build w C D (tree n)).1
    let T := Finish.victor m b g L
    (Trace.advance (step m b))^[time n r B D] (start B D w C g) =
      .run (.run (Finish.over C w B D (.done (Finish.graph g) (halves m n T.card) (mask (vs n) T)))) := by
  intro L T
  have a := prepare m b r (Key.fields C) (Finish.graph g) h
  have t := (Within.fromRun (Route.run C m b h g)).lift
    (g:=step m b) State.run (by intro i j e;simp only [step,e,Option.map_some])
  exact (a.trans t).run rfl

theorem sixteen [NeZero n] (g : Fin n → Fin n → Bool) {A : Mat (Fin n)}
    (ha : ∀ p, (graphQ g p:ℝ) = A p)
    (w : DistQ n) {d : Fin n → ℝ} (hw : ∀ i, (w i:ℝ) = d i) (hd : ∀ i, 0 < d i)
    (C : Fin r → Cut (Fin n)) (c : Fin r → ℝ) (H : Mat (Fin n)) {ε K mass : ℝ}
    (hε : 0 < ε) (hk : 0 ≤ K) (hm : 0 ≤ mass)
    (he : ∀ p, H p = ∑ i, if inside (C i) p then c i else 0)
    (hc : ∀ i, |c i| * (part d C univ (i,true) * part d C univ (i,false)) ≤ K * mass)
    (herr : ∀ S, |rect (A - full d H) S| ≤ ε*mass/4)
    (h : Key.Input B (Dynamic.grid r n K ε) w) (m b : Bool) :
    let D := Dynamic.grid r n K ε
    let L := (TableRun.build w C D (tree n)).1
    let T := Finish.victor m b g L
    (Trace.advance (step m b))^[time n r B D] (start B D w C g) =
      .run (.run (Finish.over C w B D (.done (Finish.graph g) (halves m n T.card) (mask (vs n) T)))) ∧
    T ∈ L ∧ ∀ S : Finset (Fin n), halves m n S.card → halves m n T.card ∧
      signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) + ε*mass := by
  obtain ⟨hv,ht,hh⟩ := valid n
  exact ⟨optimize g w C h m b,(Finish.sixteen g ha w hw hd (tree n) hv ht hh C c H
    hε hk hm he hc herr h m b).2⟩
end GraphRegularity.Gate.Balanced.Launch
