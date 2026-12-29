import Review89.Probes
import Review87.Trees
import Spanning.Paint
import Mathlib.Data.Fintype.EquivFin

namespace Spanning.Review89.Weighted
open Finset
variable {n t : ℕ} {Hvy : Net n}

def flip (e : Fin t × Bool ≃ Vertex n) (v : Vertex n) :=
  e ((e.symm v).1,!(e.symm v).2)

theorem perfect (t : ℕ) : ∃ Hvy : Net (2*t), Matching Hvy := by
  have eq : Nonempty (Fin t × Bool ≃ Vertex (2*t)) := by
    apply Fintype.card_eq.mp
    simp [Vertex,mul_comm]
  obtain ⟨e⟩ := eq
  have inv (v) : flip e (flip e v) = v := by simp [flip]
  have diff (v) : v ≠ flip e v := by
    intro h
    have g := congrArg (fun z => (e.symm z).2) h
    simp [flip] at g
  let L := (full (2*t)).filter fun f => flip e f.1 = f.2
  have test (x y) : key x y ∈ L ↔ y = flip e x := by
    unfold L
    rw [mem_filter,link]
    rcases Breadth.order_key x y with z|z <;> rw [z]
    · exact ⟨fun h => h.2.symm,fun h => ⟨by rw [h];exact diff _,h.symm⟩⟩
    · constructor
      · intro h
        have a : flip e y = x := h.2
        rw [← a,inv]
      · intro h
        subst y
        exact ⟨diff _,inv _⟩
  exact ⟨L,filter_subset ..,fun x => ⟨flip e x,(test ..).mpr rfl,fun y m => (test x y).mp m⟩⟩

theorem degree_count (G : Net n) (s : Simple G) (d : ℕ)
    (rows : ∀ x, (univ.filter (fun y => key x y ∈ G)).card = d) :
    2*G.card = n*d := by
  let I := Review87.Trees.rowOrder G s
  have r (v : Vertex n) : I.degree v = d := by
    change (univ.filter fun y => key v y ∈ G).toList.length = d
    rw [length_toList,rows]
  have q := Levels.handshake I
  rw [sum_congr rfl (fun v _ => r v),sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,
    Fintype.card_fin] at q
  exact q.symm

theorem complete_edges (n : ℕ) : 2*(full n).card = n*(n-1) := by
  apply degree_count _ (simple n)
  intro x
  have eq : (univ.filter (fun y => key x y ∈ full n)) = univ.erase x := by
    ext y
    simp [link,ne_comm]
  rw [eq,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem heavy_edges (mh : Matching Hvy) : 2*Hvy.card = n := by
  have q : 2*Hvy.card = n*1 := by
    apply degree_count _ (fun e he => simple n e (mh.1 he))
    intro x
    obtain ⟨y,g,u⟩ := mh.2 x
    have eq : (univ.filter (fun z => key x z ∈ Hvy)) = {y} := by
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨u z,fun h => h.symm ▸ g⟩
    rw [eq,card_singleton]
  simpa using q

theorem eligible (mh : Matching Hvy) (hn : 2 ≤ n) :
    2*(full n \ Hvy).card = n*(n-2) := by
  have u := card_sdiff_add_card_eq_card mh.1
  have h : n*(n-2)+n = n*(n-1) := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have q := heavy_edges mh
  have r := complete_edges n
  omega

/-- Best-case topology access, one arbitrary weight per adaptive
probe. For 2/3 success, p+s ≥ n(n−2)/3. -/
theorem quadratic {S : Type} {p k M s : ℕ} (coins : Finset S) (live : coins.Nonempty)
    (P : S → Reader (2*t) p) (tp : 0 < t) (big : 2 ≤ M) (gap : k < M)
    (ok : ∀ c : Cost (2*t), OneHeavy c M →
      2 * coins.card ≤ 3 * (winners coins P s k c).card) :
    (2*t)*(2*t-2) ≤ 3*(p+s) := by
  obtain ⟨_,mh⟩ := perfect t
  rw [← eligible mh (by omega)]
  exact worst_case coins live P mh big gap ok

end Spanning.Review89.Weighted
