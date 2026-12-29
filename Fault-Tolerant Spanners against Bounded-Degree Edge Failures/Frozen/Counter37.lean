prelude
import Mirror37
namespace Twin
open JointCover Host Fabric Flow36
variable {A V E : Type} [DecidableEq V] {phys : E → V × V} {G : List E}
  {p : Path V (Edge E)} {x y : V} {T : Table V (Edge E)} {n L : Nat}

/-- In the directed solver each arc already has a fixed orientation. -/
def wrong (phys : E → V × V) (a : Arc V (Edge E)) : Nat :=
  match a.tag with
  | none => 0
  | some b => if endpoint phys b = (a.src,a.dst) then 0 else 1

theorem direct (h : Chain (endpoint phys) (keys G) x y p)
    (dir : mass p (wrong phys) = 0) :
    Walk phys G x y (edges p) := by
  induction h with
  | nil => exact .nil _
  | @cons a p y ha _ ih =>
    rw [mcons] at dir
    have h0 : wrong phys a = 0 := by omega
    have hp := ih (by omega)
    change Walk _ _ _ _ (a.tag.toList ++ edges p)
    unfold Flow36.Valid at ha
    unfold wrong at h0
    cases he : a.tag with
    | none =>
      rw [he] at ha
      change a.src = a.dst at ha
      rw [ha];exact hp
    | some b =>
      rw [he] at ha h0
      have eq : endpoint phys b = (a.src,a.dst) := by
        by_cases eq : endpoint phys b = (a.src,a.dst)
        · exact eq
        · simp [eq] at h0
      have hh : Walk phys G (endpoint phys b).2 y (edges p) := by rw [eq];exact hp
      have hz := Walk.step (b := b) ((mem_keys.mp ha.1)) hh
      rw [eq] at hz
      exact hz

def decode (x : V) (n : Nat) (T : Table V (Edge E)) : Bag E :=
  (Flow36.split x n (align x T (fun _ => 0) n)).map (fun z => (z.1,edges z.2))

structure Directed (phys : E → V × V) (G : List E) (x y : V) (L n : Nat)
    (T : Table V (Edge E)) : Prop where
  height : T.length ≤ L
  layers : Suffix (endpoint phys) (keys G) x (delta y n) T (fun _ => 0) n
  direction : bill T (fun _ => wrong phys) = 0

theorem readback [DecidableEq E] (h : Directed phys G x y L n T) :
    mass (decode x n T) Prod.fst = n ∧
    (∀ z ∈ decode x n T, Walk phys G x y z.2 ∧ z.2.length ≤ L) ∧
    ∀ b, mass (decode x n T) (fun z => z.1 * mass z.2 (hit b)) = bill T (fun _ => cost b) := by
  obtain ⟨hb,hl,_,hw⟩ := align_ok h.layers
  have hz : Plus (fun _ => 0) (delta x n) = delta x n := by funext v;simp [Plus]
  rw [hz] at hb
  have H := decompose hb
  have hd := h.direction
  rw [← hw _ (fun _ => rfl),H.flows] at hd
  refine ⟨?_,?_,?_⟩
  · rw [decode,mapMass];exact H.value
  · intro z hmem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hu,ht,hs⟩ := H.chain _ hr
    have le := summand hr (fun z => z.1 * price z.2 (fun _ => wrong phys))
    rw [hd,same] at le
    have hn : mass r.2 (wrong phys) = 0 := by
      have := Nat.le_mul_of_pos_left (mass r.2 (wrong phys)) hu
      omega
    have length := (project ht).2.1
    exact ⟨direct ht hn,Nat.le_trans length (Nat.le_trans (Nat.le_of_eq (hs.trans hl)) h.height)⟩
  · intro b
    rw [decode,mapMass,← hw _ (fun _ => rfl),H.flows]
    exact list_congr fun z _ => by rw [same,edges,mjoin];rfl

variable [DecidableEq E]
def decoded (g : A → V × V) (R : Key A → Nat) (T : Key A → Table V (Edge E)) :
    Twin.Plan A E := fun k => decode (endpoint g k).1 (R k) (T k)

def meter (xs : List A) (R : Key A → Nat) (T : Key A → Table V (Edge E)) :
    Label A E → Nat
  | .inl k => R k
  | .inr b => paired xs (fun k => bill (T k) (fun _ => cost b))

variable {g : A → V × V} {R : Key A → Nat} {F : Key A → Table V (Edge E)} {xs : List A}
theorem counters [DecidableEq A] (nd : xs.Nodup)
    (flows : ∀ k : Key A, k.1 ∈ xs →
      Directed phys G (endpoint g k).1 (endpoint g k).2 L (R k) (F k)) :
    Legal g phys xs G L (decoded g R F) ∧ score xs (decoded g R F) = paired xs R ∧
    ∀ u ∈ arcs xs G, raw xs (decoded g R F) u = meter xs R F u := by
  have hv (k : Key A) (hk : k.1 ∈ xs) := readback (flows k hk)
  refine ⟨fun k hk => (hv k hk).2.1,?_,?_⟩
  · unfold score paired decoded
    exact list_congr fun a ha => by simp only [(hv (a,false) ha).1,(hv (a,true) ha).1]
  · rintro (k|b) hu
    · rw [stub_use nd (stub_mem.mp hu)]
      exact (hv _ (stub_mem.mp hu)).1
    · rw [road_use,meter,traffic,paired,paired]
      unfold decoded
      exact list_congr fun a ha => by rw [(hv (a,false) ha).2.2,(hv (a,true) ha).2.2]
end Twin
