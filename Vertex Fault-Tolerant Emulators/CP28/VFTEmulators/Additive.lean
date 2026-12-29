import VFTEmulators.Construction

namespace VFTEmulators
open Finset
noncomputable section

def block (n f s : ℕ) := n*s/f + 1

theorem enough {n f s t : ℕ} (hf : 0 < f) (ht : n*f ≤ s*t) :
    n*n ≤ block n f s * t := by
  apply Nat.le_of_mul_le_mul_left _ hf
  calc
    f * (n*n) = n * (n*f) := by ring
    _ ≤ n * (s*t) := Nat.mul_le_mul_left _ ht
    _ = n*s*t := by ring
    _ ≤ f*block n f s*t := Nat.mul_le_mul_right t (Nat.lt_mul_div_succ _ hf).le
    _ = _ := by ring

theorem budget {n f s : ℕ} (hn : 0 < n) :
    n*(s+f) + block n f s * rounds n f ≤ n*(s+f)*(1+6*Nat.clog 2 (n+1)) := by
  have h : block n f s * f ≤ n*(s+f) := by
    unfold block
    rw [add_mul,one_mul,mul_add]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.le_mul_of_pos_left _ hn)
  unfold rounds
  calc
    _ = n*(s+f) + block n f s*f*(6*Nat.clog 2 (n+1)) := by ring
    _ ≤ n*(s+f) + n*(s+f)*(6*Nat.clog 2 (n+1)) := by gcongr
    _ = _ := by ring

variable {V : Type*} [DecidableEq V] [Fintype V] {f s r : ℕ}
local notation "N" => Fintype.card V

theorem good_stretch (G : Graph V) (four : Bool) (hf : 0 < f)
    (hs : N*f ≤ s^power four)
    (w : Tape (V × V) (block N f s) r)
    (hw : w ∉ bad (block N f s) r (targets (f := f) G (s+f) four)) :
    Additive G (output G (s+f) w) f (slack four) := by
  apply dense_suffices (dense G (s+f)) (fun _ _ => light_all w)
  intro F hF x y hx hy dx dy
  obtain ⟨c,rfl⟩ := encodable F hF
  have hp : 0 < power four := by cases four <;> decide
  have he : N*f ≤ s * s^(power four - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp]
    exact hs
  have hi : Fintype.card (V × V) ≤
      block N f s * (targets G (s+f) four (c,x,y)).card := by
    rw [Fintype.card_prod]
    exact (enough hf he).trans (Nat.mul_le_mul_left _ (target_size four c hF dx dy))
  obtain ⟨i,hit⟩ := hits hw _ hi
  obtain ⟨hu,hv⟩ := mem_product.mp hit
  obtain ⟨um,uf⟩ := mem_sdiff.mp hu
  obtain ⟨gu,eu⟩ := retain w um
  have link := take_link G (s+f) w i
  cases four
  · have h : (w i).2 = y := mem_singleton.mp hv
    rw [h] at link
    simpa [slack] using plus_two hx uf hy gu eu link
  · obtain ⟨vm,vf⟩ := mem_sdiff.mp hv
    obtain ⟨gv,ev⟩ := retain w vm
    simpa [slack] using plus_four hx uf vf hy gu eu gv ev link

theorem has_root (n f : ℕ) (four : Bool) : ∃ s : ℕ, n*f ≤ s^power four :=
  ⟨n*f, Nat.le_self_pow (by cases four <;> decide) _⟩

def scale (n f : ℕ) (four : Bool) := Nat.find (has_root n f four)

theorem scale_exact (n f : ℕ) (four : Bool) :
    n*f ≤ scale n f four ^ power four ∧
    ∀ i < scale n f four, i ^ power four < n*f :=
  ⟨Nat.find_spec (has_root n f four), fun _ hi => lt_of_not_ge (Nat.find_min (has_root n f four) hi)⟩

def cap (n f : ℕ) (four : Bool) :=
  n*(scale n f four + f)*(1+6*Nat.clog 2 (n+1))

abbrev Space (V : Type*) [Fintype V] (f : ℕ) (four : Bool) :=
  Tape (V × V) (block (Fintype.card V) f (scale (Fintype.card V) f four))
    (rounds (Fintype.card V) f)

def construct (G : Graph V) (f : ℕ) (four : Bool) (w : Space V f four) :=
  output G (scale N f four + f) w

/-- Uniform finite tape. The exceptional set is common to every surviving pair and fault set. -/
theorem randomized (G : Graph V) (four : Bool) (hf : 0 < f) (hfn : f ≤ N) :
    ∃ B : Finset (Space V f four),
      (N+1)^(3*f) * B.card ≤ Fintype.card (Space V f four) ∧
      (∀ w, (construct G f four w).card ≤ cap N f four) ∧
      (∀ w ∉ B, Additive G (construct G f four w) f (slack four)) ∧
      ∃ w, w ∉ B := by
  have hn := lt_of_lt_of_le hf hfn
  let : Nonempty V := Fintype.card_pos_iff.mp hn
  let s := scale N f four
  let S := targets (f := f) G (s+f) four
  have hb : 0 < block N f s := Nat.succ_pos _
  refine ⟨bad (block N f s) (rounds N f) S, failure_bound S hb hf (index_card V f),
    fun w => (output_size _ _ w).trans (budget hn), ?_, exists_good S hb hf hn (index_card V f)⟩
  exact fun w hw => good_stretch G four hf (scale_exact N f four).1 w hw

theorem additive_exists (G : Graph V) (four : Bool) (hf : 0 < f) (hfn : f ≤ N) :
    ∃ H : Graph V, Additive G H f (slack four) ∧ H.card ≤ cap N f four := by
  obtain ⟨_,_,h,g,w,hw⟩ := randomized G four hf hfn
  exact ⟨_,g w hw,h w⟩

theorem theorem_1_4 (G : Graph V) (hf : 0 < f) (hfn : f ≤ N) :
    ∃ H : Graph V, Additive G H f 2 ∧
      H.card ≤ N*(2*scale N f false)*(1+6*Nat.clog 2 (N+1)) := by
  obtain ⟨H,h,b⟩ := additive_exists G false hf hfn
  have hfs : f ≤ scale N f false := by
    have a : N*f ≤ scale N f false ^ 2 := (scale_exact N f false).1
    nlinarith
  refine ⟨H,h,b.trans ?_⟩
  unfold cap
  gcongr
  omega

theorem theorem_1_5 (G : Graph V) (hf : 0 < f) (hfn : f ≤ N) :
    ∃ H : Graph V, Additive G H f 4 ∧
      H.card ≤ N*(scale N f true + f)*(1+6*Nat.clog 2 (N+1)) :=
  additive_exists G true hf hfn

end
end VFTEmulators
