prelude
import Branch
namespace Sharp
open JointCover LocalGraph TraceBound
variable {n r b m : Nat} {s : List (V n)} {F : V n → V r} {l : List (E n)}

def total (b : Nat) (y : V n) : Nat → V n → List (E n) → Nat
  | 0,x,l => if x = y then (avg b l).natAbs else 0
  | t+1,x,l => mass (vs n) fun z => total b y t z (add x z l)

theorem added {x z : V n} (i : inj s F) (hx : x ∈ s) (hz : z ∈ s) :
    (add x z l).map (rename F) = add (F x) (F z) (l.map (rename F)) := by
  by_cases he : x = z
  · simp [add,he]
  · simp [add,he,show F x ≠ F z from fun eq => he (i _ hx _ hz eq),rename_key]

theorem compare (hp : 0 < b) (hb : n ≤ b*m) (hr : 4*m+1 ≤ r) (hm : 0 < m)
    (t : Nat) {x y : V n} (p : Prefix s l) (i : inj s F)
    (hx : x ∈ s) (hy : y ∈ s) (ht : l.length + t ≤ 2*m) :
    total b y t x l * (b^s.length * (samples r 3).length) ≤
    total 3 (F y) t (F x) (l.map (rename F)) * ((samples n b).length*b^(2*m)*2^s.length*b) := by
  induction t generalizing s F x l with
  | zero =>
    rw [total,total]
    by_cases he : x = y
    · subst x; simp only [↓reduceIte];exact price hp p i ht
    · simp [he]
  | succ t ih =>
    have hlen (z : V n) : (add x z l).length + t ≤ 2*m := by
      unfold add;split
      · omega
      · rw [List.length_cons];omega
    obtain ⟨a,hd,hs,hl⟩ := p.tree
    have := hd.length_le_of_subset hs
    rw [total,total]
    apply branch hp hb (by omega) hm p.nd i
    · intro z hz
      have hh := ih (old p hx hz) i hz hy (hlen z)
      rwa [added i hx hz] at hh
    · intro z hz w hw
      let G := fun j => if j = z then w else F j
      have agree (j) (hj : j ∈ s) : G j = F j := by
        have ne : j ≠ z := fun he => hz (he ▸ hj)
        simp [G,ne]
      have ew : G z = w := by simp [G]
      have inew : inj (z::s) G := by
        intro j hj k hk eq
        rcases List.mem_cons.mp hj with hj|hj <;> rcases List.mem_cons.mp hk with hk|hk
        · exact hj.trans hk.symm
        · rw [hj,ew,agree k hk] at eq
          exact False.elim (hw (eq.symm ▸ List.mem_map_of_mem hk))
        · rw [hk,agree j hj,ew] at eq
          exact False.elim (hw (eq ▸ List.mem_map_of_mem hj))
        · rw [agree j hj,agree k hk] at eq
          exact i _ hj _ hk eq
      have me : l.map (rename G) = l.map (rename F) := by
        apply List.map_congr_left
        intro e he
        obtain ⟨h₁,h₂,_⟩ := p.valid _ he
        rw [rename,rename,agree e.1 h₁,agree e.2 h₂]
      have hh := ih (fresh p hx hz) inew (.head _) (.tail _ hy) (hlen z)
      rw [added inew (.tail _ hx) (.head _),agree y hy,agree x hx,ew,me,List.length_cons,
        Nat.pow_succ b,Nat.pow_succ 2] at hh
      apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hh (Nat.le_of_eq (by ac_rfl)))
end Sharp
