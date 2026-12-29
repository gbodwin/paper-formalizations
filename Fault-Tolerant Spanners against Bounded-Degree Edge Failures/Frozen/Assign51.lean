prelude
import Joint51
namespace Prose51
open JointCover LocalGraph Coordinate Event38 Duo47 Select49 Corrected Branch38 ClusterLaw
variable {J U F : Type} [DecidableEq U] [DecidableEq F] [DecidableEq J]
 {n : J → Nat} {v : ∀ i, V (n i) → U} {S : J → U → Bool} {phys : F → U × U}
 {G : List F} {js : List J} {q h W a T N M c k j : Nat} {P Q : J → Nat}

theorem select (s : Setup phys v G js S q h W M c N k j)
    (f : Draw n) (size : ∀ i ∈ js, n i≤N) (ready : allReady js W a T f) :
    ∃ p : Paths n F, ∃ b, (∀ i ∈ js, Mapped phys (v i) G (f i) M c (p i)) ∧
      Embeds (ends v) phys (labels js f) G M (2*q*c) b ∧
      Good phys v G js S q W a T M c N (pieces G f p b) := by
  have step (i : J) : ∃ p, i ∈ js → Mapped phys (v i) G (f i) M c p := by
    by_cases t : i ∈ js
    · obtain ⟨p,hp⟩ := byShort (s.inj i t) (s.geo.diameter i t) (s.host _ _) _ (ready i t).high
      exact ⟨_,fun _ => hp⟩
    · exact ⟨fun _ => [],fun hi => (t hi).elim⟩
  obtain ⟨p,hp⟩ := Classical.skolem.mp step
  have cov := cover s.geo size ready
  have sh : ∀ z ∈ labels js f, AtMost phys G h (ends v z) := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp hz
    exact cov.short i hi _ hz
  obtain ⟨b,hb⟩ := Batch.scale s.host q _ _ _ cov.unique sh (JointCover.budget cov.overlap cov.degree)
  have x : ∀ i ∈ js, Mapped phys (v i) G (f i) M (round c) (p i) :=
    fun i hi => ⟨(hp i hi).1,fun e => Nat.le_trans ((hp i hi).2 e) (by unfold round;omega)⟩
  have y : Embeds (ends v) phys (labels js f) G M (round (2*q*c)) b :=
    ⟨hb.1,fun e => Nat.le_trans (hb.2 e) (by unfold round;omega)⟩
  exact ⟨p,b,hp,hb,service s.geo size ready s.nd s.inj x y,simultaneous s.geo size ready y⟩

theorem direct (s : Setup phys v G js S q h W M c N k j)
    (win : ∀ i ∈ js, Event38.Window (n i) N W a T (P i) (Q i)) :
    ∃ p : Draw n → Paths n F, ∃ b : Draw n → Tag n → List F,
      risk (graphDraw n P Q js k) (fun f =>
        (∀ i ∈ js, Mapped phys (v i) G (f i) M c (p f i)) ∧
        Embeds (ends v) phys (labels js f) G M (2*q*c) (b f) ∧
        Good phys v G js S q W a T M c N (pieces G f (p f) (b f))) (js.length*2) (N^5) := by
  let GoodPair := fun (f : Draw n) (p : Paths n F) (b : Tag n → List F) =>
    (∀ i ∈ js, Mapped phys (v i) G (f i) M c (p i)) ∧
    Embeds (ends v) phys (labels js f) G M (2*q*c) b ∧
    Good phys v G js S q W a T M c N (pieces G f p b)
  have choose (f : Draw n) : ∃ p b, allReady js W a T f → GoodPair f p b := by
    by_cases e : allReady js W a T f
    · obtain ⟨p,b,y⟩ := select s f (fun i hi => (win i hi).order) e
      exact ⟨p,b,fun _ => y⟩
    · exact ⟨fun _ _ => [],fun _ => [],fun h => (e h).elim⟩
  obtain ⟨p,hp⟩ := Classical.skolem.mp choose
  obtain ⟨b,hb⟩ := Classical.skolem.mp hp
  have gr : risk (graphDraw n P Q js k) (allReady js W a T) (js.length*2) (N^5) :=
    together (ok := fun _ => Ready W a T) fun i hi => Bits46.graph_ok (win i hi) s.hk
  refine ⟨p,b,?_⟩
  have r := map_risk (g:=id) (Q:=fun f => GoodPair f (p f) (b f)) gr hb
  rw [List.map_id] at r
  exact r
end Prose51
