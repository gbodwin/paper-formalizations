import Spanning.FiniteMirror

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R k : ℕ} {a : Index (Vertex n)} {B : Banks n L}

def editBanks (ins : Bool) (B : Banks n L) (d : Vertex n → ℕ) (x : Vertex n) : Banks n L :=
  let u := enc L (d x)
  if 0 < u.val then writeSlot ins B (bin u).val u x else B

theorem edit_banks (h : Limits n L R) (I : Input n) (x : Vertex n) (ins : Bool)
    (z : Represents a B)
    (u : ∀ i < L, Represents (update L ins a i (I.degree x) x).val
      (writeSlot ins B (enc L i) (enc L (I.degree x)) x)) :
    Represents (adjust L ins a I.degree x).val (editBanks ins B I.degree x) := by
  have d := exact_enc (smaller (within h).1 (I.degree_small x).le)
  by_cases e : 0 < I.degree x
  · obtain ⟨p,_,_⟩ := bin_eq h I x e
    simp only [adjust,editBanks,d,e,ite_true,p]
    rw [read_back p]
    exact u _ (bin_lt h I x e.ne').1
  · simpa only [adjust,editBanks,d,e,ite_false] using z

theorem bank_push (h : Limits n L R) (I : Input n) (x : Vertex n) (r : Rows a k)
    (kn : k < n) (z : Represents a B) :
    Represents (changeRow L true a I.degree x).val (editBanks true B I.degree x) := by
  rw [← adjust_push h r kn I x]
  exact edit_banks h I x _ z (fun _ row => write_push h r kn I x row z)

theorem bank_pop (h : Limits n L R) (I : Input n) (x : Vertex n) (r : Rows a n)
    (z : Represents a B) :
    Represents (changeRow L false a I.degree x).val (editBanks false B I.degree x) := by
  rw [← adjust_pop h r I x]
  exact edit_banks h I x _ z (fun _ row => write_pop h r I x row z)

end Spanning.Memory.Register
