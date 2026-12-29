prelude
import Joint55
namespace Pack55
open JointCover LocalGraph Coordinate Event38 Duo47 Select49 Corrected Branch38 ClusterLaw Prose51
variable {J : Type} [DecidableEq J] {n : J → Nat} {N W B H h s q U T a : Nat}
  {v : ∀ i, V (n i) → Fin N} {S : J → Fin N → Bool} {js : List J}
  {G : List (E N)}

def own (G : List (E N)) (v : ∀ i, V (n i) → Fin N)
    (W B H : Nat) (f : Draw n) : Paths n (E N) :=
  fun i => lay (Pad.via (v i) id) G N W B H 1 1 (graph (f i))

def shared (G : List (E N)) (v : ∀ i, V (n i) → Fin N) (js : List J)
    (W B H q : Nat) (f : Draw n) :=
  lay (ends v) G N W B H q 2 (labels js f)

def outputs (G : List (E N)) (v : ∀ i, V (n i) → Fin N) (js : List J)
    (W B H q : Nat) (f : Draw n) :=
  pieces G f (own G v W B H f) (shared G v js W B H q f)

theorem linked (nd : G.Nodup) (ex : Expands G W h s B) (pw : 0<W) (wide : 0<s*h)
    (pq : 0<q) (qn : q≤N) (cap : U≤W)
    (ge : Geometry id G js v S q h 1)
    (inj : ∀ i ∈ js, ∀ x y, v i x = v i y → x=y)
    (sz : ∀ i ∈ js, n i ≤ N)
    (f : Draw n) (ready : allReady js U a T f) :
    Good id v G js S q U a T (s*h) (fee N W B (s*h)) N (outputs G v js W B (s*h) q f) := by
  let c := fee N W B (s*h)
  have hp (i) (hi : i ∈ js) :
      Mapped id (v i) G (f i) (s*h) (round c) (own G v W B (s*h) f i) := by
    have bound : N*(1*W)<2^(1*((N*W).log2+1)) := by
      rw [Nat.one_mul,Nat.one_mul];exact Nat.lt_log2_self
    have l (x : Fin N) : load (Pad.via (v i) id) (graph (f i)) x ≤ 1*W := by
      have m := Pad.project_degree (g:=id) (links:=graph (f i)) (v i) x
        (fun _ _ => ⟨LocalGraph.mem _,LocalGraph.mem _⟩) (ready i hi).high (ge.fibers i hi x)
      rw [Nat.mul_one] at m
      exact Nat.le_trans m (Nat.mul_le_mul (by unfold present;split <;> decide) cap)
    have p := use LocalGraph.mem (LocalGraph.size N) nd ex pw wide (by decide : 0<1)
      bound (simple (f i)) (fun z _ => ge.diameter i hi z.1 z.2) l
    exact ⟨p.1,fun e => Nat.le_trans (p.2 e) (by change 1*1*c≤round c;unfold round;omega)⟩
  have cov := cover ge sz ready
  have sh : ∀ z ∈ labels js f, AtMost id G h (ends v z) := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp hz
    exact cov.short i hi _ hz
  have p := use LocalGraph.mem (LocalGraph.size N) nd ex pw wide pq (two pw qn)
    cov.unique sh (fun x => Nat.le_trans (JointCover.budget cov.overlap cov.degree x)
      (Nat.mul_le_mul_left _ cap))
  have hb : Embeds (ends v) id (labels js f) G (s*h) (round (2*q*c))
      (shared G v js W B (s*h) q f) :=
    ⟨p.1,fun e => Nat.le_trans (p.2 e) (by unfold round c;omega)⟩
  exact ⟨service ge sz ready nd inj hp hb,Duo47.simultaneous ge sz ready hb⟩
end Pack55
