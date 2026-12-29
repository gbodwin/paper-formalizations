prelude
import Residual47
namespace Duo47
open JointCover Branch38 Event38 Fabric

structure Counters (A U F : Type) where
  raw : Twin.Key A → Nat
  rows : Twin.Key A → Flow36.Table U (Twin.Edge F)

variable {A U F : Type} [DecidableEq A] [DecidableEq U] [DecidableEq F]
    {g : A → U × U} {phys : F → U × U} {G : List F} {xs : List A}
    {L c N j k B : Nat} {r : Counters A U F}

def ok (g : A → U × U) (phys : F → U × U) (xs : List A) (G : List F)
    (L c N : Nat) (r : Counters A U F) :=
  (∀ u : Twin.Key A, u.1 ∈ xs →
    Twin.Directed phys G (Twin.endpoint g u).1 (Twin.endpoint g u).2 L (r.raw u) (r.rows u)) ∧
  Twin.Approx g phys xs G (fun _ => 1) L c (100*(G.length*N*c)) r.raw r.rows

def rows (g : A → U × U) (phys : F → U × U) (xs : List A) (G : List F)
    (L c : Nat) (r : Counters A U F) (i : A × Nat) :=
  let s := (Twin.scale xs G (fun _ => 1) c r.raw r.rows).num
  let P := Twin.decoded g r.raw r.rows
  Bits46.pack (g i.1).1 (g i.1).2 (Twin.units P s i.1) (Twin.backflow g phys L P s i.1)

def sample (g : A → U × U) (phys : F → U × U) (xs : List A) (G : List F)
    (L c k : Nat) (r : Counters A U F) :=
  Bits46.real [] (rows g phys xs G L c r) (Appendix.jobs xs (fun _ => 1))
    Appendix.project (fun _ => []) k

def embedLaw (g : A → U × U) (phys : F → U × U) (xs : List A) (G : List F)
    (L c k : Nat) (solve : List (Counters A U F)) :=
  fallback (fun _ => []) (thenDraw solve (sample g phys xs G L c k))

def round (c : Nat) := 11*c/10

theorem physical (mg : 0 < G.length) (hn : 0 < N) (hc : 0 < c)
    (hj : 400*j ≤ c) (hg : G.length*N^5 ≤ 2^j) (hk : N^5 ≤ 2^k)
    (nd : xs.Nodup) (off : ∀ a ∈ xs, (g a).1 ≠ (g a).2)
    (feas : ∃ p, Embeds g phys xs G L c p) (valid : ok g phys xs G L c N r) :
    risk (sample g phys xs G L c k r) (Embeds g phys xs G L (round c)) 2 (N^5) := by
  obtain ⟨b,hb⟩ := feas
  have sz := Appendix.totalBound off hn hb
  have em : Embeds (fun z => g z.1) phys (Appendix.jobs xs (fun _ => 1))
      G L c (fun z => b z.1) := by
    rw [Appendix.oneJob]
    constructor
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact hb.1 x hx
    · intro e
      rw [List.flatMap_map]
      exact hb.2 e
  obtain ⟨hp,_,_,ht⟩ := Twin.lemma33 nd (fun _ _ => by decide) hc hj
    (Nat.mul_pos (Nat.mul_pos mg hn) hc) sz ⟨_,em⟩ valid.1 valid.2
  let U' := Bits46.ideal [] (rows g phys xs G L c r) (Appendix.jobs xs (fun _ => 1))
  have eq : U' = Appendix.samples xs (fun _ => 1)
      (Twin.menu37 g phys xs G (fun _ => 1) L c r.raw r.rows) := by
    simp only [U',Bits46.ideal,rows,Bits46.pack_eq]
    rfl
  apply Bits46.timed (a := 1) hk
  change risk (fallback _ (U'.map Appendix.project)) _ _ _
  rw [eq]
  simp only [fallback,List.length_map,Nat.ne_of_gt hp,↓reduceIte]
  apply changeDen (a := G.length) (D := 2^j) _ (Nat.pow_pos (by decide)) (by simpa using hg)
  refine ⟨by rw [List.length_map];exact hp,?_⟩
  rw [List.length_map,Nat.mul_comm _ G.length]
  apply Nat.le_trans _ ht
  apply Nat.mul_le_mul_right
  rw [Sample.count,mapMass,Sample.count]
  apply mono
  intro t _
  by_cases he : Embeds (fun z => g z.1) phys (Appendix.jobs xs (fun _ => 1))
      G L (11*c/10) t
  · have good : Embeds g phys xs G L (round c) (Appendix.project t) :=
      Appendix.oneEmbed (ends := g) he
    simp [good]
  · rw [Sample.yes he]
    exact Bits46.unit_bound _

theorem solve_once {solve : List (Counters A U F)}
    (mg : 0 < G.length) (hn : 0 < N) (hc : 0 < c)
    (hj : 400*j ≤ c) (hg : G.length*N^5 ≤ 2^j) (hk : N^5 ≤ 2^k)
    (nd : xs.Nodup) (off : ∀ a ∈ xs, (g a).1 ≠ (g a).2)
    (feas : ∃ p, Embeds g phys xs G L c p)
    (sol : risk solve (ok g phys xs G L c N) B (N^5)) :
    risk (embedLaw g phys xs G L c k solve) (Embeds g phys xs G L (round c)) (B+2) (N^5) := by
  have pos := total (next := sample g phys xs G L c k) (fun _ => Bits46.live ..) sol.1
  simp only [embedLaw,fallback,Nat.ne_of_gt pos,↓reduceIte]
  exact joint sol (fun _ _ => Bits46.live ..)
    (fun _ _ h => physical mg hn hc hj hg hk nd off feas h)
end Duo47
