import LightEFTSpanners.CorrectedFlowTariff

/-! Charged ordered search. Return the same first match as List.find?.
The bound works with an upper bound per visit and allows early exit. -/
namespace LightEFTSpanners.Pack.Meter
variable {A : Type*}

/-- Delay the recursive result to make short circuiting explicit. -/
def seek (p : A → Bool × ℕ) (xs : List A) : Option A × ℕ :=
  List.rec (motive := fun _ => Unit → Option A × ℕ) (fun _ => (none,1))
    (fun a _ tail _ =>
      let z := p a
      if z.1 then (some a,2+z.2) else
        let r := tail ()
        (r.1,2+z.2+r.2)) xs ()

theorem seek_cons (p : A → Bool × ℕ) (a : A) (xs : List A) :
    seek p (a::xs) =
      if (p a).1 then (some a,2+(p a).2) else
        ((seek p xs).1,2+(p a).2+(seek p xs).2) := rfl

theorem seek_spec {p : A → Bool × ℕ} {f : A → Bool} {c : ℕ} (xs : List A)
    (h : ∀ a ∈ xs, (p a).1 = f a ∧ (p a).2 ≤ c) :
    (seek p xs).1 = xs.find? f ∧ (seek p xs).2 ≤ 1 + xs.length*(2+c) := by
  induction xs with
  | nil => simp [seek]
  | cons a xs ih =>
    obtain ⟨ha,hc⟩ := h a List.mem_cons_self
    obtain ⟨ht,htc⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [seek_cons,List.find?_cons,ha,List.length_cons,Nat.succ_mul]
    cases hf : f a <;> simp [ht] <;> omega

def every (p : A → Bool × ℕ) (xs : List A) : Bool × ℕ :=
  let z := seek (fun a => let v := p a; (!v.1,v.2)) xs
  (z.1.isNone,z.2)

theorem every_spec {p : A → Bool × ℕ} {f : A → Bool} {c : ℕ} (xs : List A)
    (h : ∀ a ∈ xs, (p a).1 = f a ∧ (p a).2 ≤ c) :
    (every p xs).1 = xs.all f ∧ (every p xs).2 ≤ 1 + xs.length*(2+c) := by
  obtain ⟨he,hc⟩ := seek_spec (p:=fun a => (!(p a).1,(p a).2)) (f:=fun a => !(f a)) (c:=c)
    xs (fun a ha => ⟨congrArg Bool.not (h a ha).1,(h a ha).2⟩)
  refine ⟨?_,hc⟩
  unfold every
  dsimp only
  rw [he]
  apply Bool.eq_iff_iff.mpr
  simp [List.find?_eq_none,List.all_eq_true]

end LightEFTSpanners.Pack.Meter
