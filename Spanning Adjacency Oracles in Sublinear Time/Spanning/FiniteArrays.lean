import Spanning.FiniteComplete

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Bounds CPU
variable {n L R i j k : ℕ} {a : Index (Vertex n)}

/-- Forward and inverse slots are separate one-dimensional banks. -/
structure Banks (n L : ℕ) where
  count : Bank L
  mass : Bank L
  atSlot : W L → Vertex n
  pos : Bank L

def Represents (a : Index (Vertex n)) (B : Banks n L) :=
  ∀ i < L,
    (B.count (enc L i)).val = (a i).count ∧
    (B.mass (enc L i)).val = (a i).weight ∧
    (∀ j < n, B.atSlot (offset n (enc L i) (enc L j)) = (a i).slot j) ∧
    ∀ x : Vertex n, (B.pos (offset n (enc L i) (enc L x.val))).val = (a i).pos x

def blankBanks (L : ℕ) (v : Vertex n) : Banks n L :=
  ⟨fun _ => enc L 0,fun _ => enc L 0,fun _ => v,fun _ => enc L 0⟩

theorem blank_ok (L : ℕ) (v : Vertex n) :
    Represents (fun _ => Packed.empty v) (blankBanks L v) := by
  intro i _
  exact ⟨zero L,zero L,fun _ _ => rfl,fun _ => zero L⟩

def putRow (B : Banks n L) (i c w j : W L) (v : Vertex n) : Banks n L :=
  ⟨Function.update B.count i c,Function.update B.mass i w,
    Function.update B.atSlot (offset n i j) v,
    Function.update B.pos (offset n i (enc L v.val)) j⟩

theorem row_index (h : Limits n L R) {q : ℕ} (p : i < L) (t : q < L) :
    enc L i = enc L q ↔ i = q := by
  have e := exact_enc (x := i) (smaller (space h).total (by omega))
  have f := exact_enc (x := q) (smaller (space h).total (by omega))
  rw [Fin.ext_iff,e,f]

theorem offset_index (h : Limits n L R) {q u : ℕ} (p : i < L) (t : q < L) (b : j < n) (d : u < n) :
    offset n (enc L i) (enc L j) = offset n (enc L q) (enc L u) ↔ i = q ∧ j = u := by
  rw [Fin.ext_iff,offset_eq h p b,offset_eq h t d]
  exact ⟨fun e => CPU.address_inj b d e,by rintro ⟨rfl,rfl⟩;rfl⟩

end Spanning.Memory.Register
