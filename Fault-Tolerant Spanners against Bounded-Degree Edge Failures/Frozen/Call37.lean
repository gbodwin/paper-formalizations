prelude
import Objective37
namespace Twin
open JointCover Host Fabric Flow36 Appendix

variable {A E V : Type} [DecidableEq A] [DecidableEq E]
  {g : A → V × V} {phys : E → V × V} {G : List E} {xs : List A}
  {L c K B j M n W : Nat} {D : A → Nat}
  {R : Key A → Nat} {T : Key A → Table V (Edge E)}

theorem scalar_iff :
    Approx g phys xs G D L c K R T ↔
    ∃ r : Rate, 0 < r.den ∧ (∀ u ∈ arcs xs G, fits (cap D c) (meter xs R T) r u) ∧
      ∀ (Q : Twin.Plan A E) (d : Nat), Legal g phys xs G L Q → Simple g phys xs Q →
        Feasible xs G D c Q ⟨1,d⟩ →
        (K-1)*score xs Q*r.den ≤ K*paired xs R*d*r.num := by
  constructor
  · intro ap
    have h := maxRate (cap D c) (meter xs R T) (arcs xs G)
    refine ⟨_,h.den,h.feasible,?_⟩
    intro Q d l s f
    have cert := ap Q d l s f
    by_cases hp : 0 < paired xs R
    · exact reaches h (positive hp) cert.2
    · rw [cert.1 (by rw [Nat.eq_zero_of_not_pos hp];simp),Nat.zero_mul]
      exact Nat.zero_le _
  · rintro ⟨r,hd,hf,ha⟩ Q d l s f
    exact rational_iff.mpr ⟨r,hd,hf,ha Q d l s f⟩

variable [DecidableEq V]
def menu37 (g : A → V × V) (phys : E → V × V) (xs : List A) (G : List E)
    (D : A → Nat) (L c : Nat) (R : Key A → Nat) (T : Key A → Table V (Edge E)) :=
  let s := (scale xs G D c R T).num
  let P := decoded g R T
  menu g (units P s) (backflow g phys L P s)

theorem lemma33 (nd : xs.Nodup) (active : ∀ a ∈ xs, 0 < D a)
    (hc : 0 < c) (hj : 400*j ≤ c) (hm : 0 < M) (size : mass xs D ≤ M)
    (em : ∃ b, Embeds (fun z => g z.1) phys (jobs xs D) G L c b)
    (flows : ∀ k : Key A, k.1 ∈ xs →
      Directed phys G (endpoint g k).1 (endpoint g k).2 L (R k) (T k))
    (ap : Approx g phys xs G D L c (100*M) R T) :
    let U := samples xs D (menu37 g phys xs G D L c R T)
    0 < U.length ∧
    (∀ f ∈ U, ∀ z ∈ jobs xs D, Connects phys G L (g z.1) (f z)) ∧
    (∀ e ∈ G, 100 * mass U (Appendix.load xs D e) ≤ (100*c+1) * U.length) ∧
    Sample.count U (fun f => ¬ Embeds (fun z => g z.1) phys (jobs xs D) G L (11*c/10) f) *
      2^j ≤ G.length * U.length := by
  obtain ⟨_,he⟩ := em
  obtain ⟨_,hf⟩ := full_of_embedding he
  obtain ⟨hd,eq⟩ := data (c := c) nd active flows
  apply Flow36.rounding hd _ hc hj
  apply from_relative hm size
  rw [eq]
  exact lower nd ap hf

/-- The host supplies feasibility only for the chosen virtual graph. -/
theorem section52 {S : List V} {h : Nat}
    (ng : G.Nodup) (mg : 0 < G.length) (hn : 0 < n) (hc : 0 < c) (hj : 400*j ≤ c)
    (nd : xs.Nodup) (off : ∀ a ∈ xs, (g a).1 ≠ (g a).2)
    (inside : ∀ a ∈ xs, (g a).1 ∈ S ∧ (g a).2 ∈ S)
    (geo : ∀ u ∈ S, ∀ v ∈ S, AtMost phys G h (u,v))
    (deg : ∀ v, JointCover.load g xs v ≤ W) (host : HostRouter phys g G h W L c)
    (flows : ∀ k : Key A, k.1 ∈ xs →
      Directed phys G (endpoint g k).1 (endpoint g k).2 L (R k) (T k))
    (ap : Approx g phys xs G (fun _ => 1) L c (100*(G.length*n*c)) R T) :
    let U := samples xs (fun _ => 1) (menu37 g phys xs G (fun _ => 1) L c R T)
    0 < U.length ∧
    Sample.count U (fun f => ¬ Success g phys xs G L (11*c/10) (S.length*W*L) f) *
      2^j ≤ G.length * U.length := by
  obtain ⟨hd,eq⟩ := data (c := c) (D := fun _ => 1) nd (fun _ _ => by decide) flows
  apply Flow36.section52 ng mg hn hc hj off inside geo deg host hd
  rintro ⟨b,hb⟩
  have emb : Embeds (fun z => g z.1) phys (jobs xs (fun _ => 1)) G L c (fun z => b z.1) := by
    rw [oneJob]
    constructor
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact hb.1 a ha
    · intro e
      rw [List.flatMap_map]
      exact hb.2 e
  obtain ⟨_,hf⟩ := full_of_embedding emb
  have hh := lower nd ap hf
  dsimp only at hh
  rw [mconst,Nat.mul_one] at hh
  rw [eq]
  exact hh
end Twin
