import OnlineReachabilityPreservers.WindowStripTotals

/-! Use every copy of the main row at once, with its actual global mean. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip.Pattern
open Finset Layout
open scoped Classical
variable {c r m d D K S B N t : ℕ} [NeZero d] [Nontrivial (ZMod d)] (p : Pattern N t)

theorem assemble (g : Profile c r (N+1) m d D K S B)
    (pos : 0 < m) (len : m+t = N+1)
    (ratio : 16*r ≤ d) (fit : d ≤ N+1) (tail : 15*(N+1) ≤ 16*t)
    (ends : ∀ j, (p.place j true).val = m+j.val)
    (cost : ∀ j, (p.place j false).val = ((m+j.val)/D - 4^((m+j.val)%(K*K)+1))*D) :
    Obstruction c r := by
  let _ := Fintype.ofFinite (Copy N d)
  let _ := Fintype.ofFinite (Support N d)
  let _ := Fintype.ofFinite (p.Port d)
  let G := Fintype.card (Copy N d)
  let A := Fintype.card (Support N d)
  let H := Fintype.card (p.Port d)
  let M := G*(N+1)+(A*(2*d)+H*2)
  let rows : p.Index d → List (Vertex N t d) := p.family
  have mainLen (x : Copy N d) : (rows (p.main x)).length = N+1 := by
    simp [rows,main,family,Layout.rows]
  have armLen (y : Support N d) : (rows (.inl (.inr y))).length = 2*d := by
    simp [rows,family,Layout.rows]
  have portLen (z : p.Port d) : (rows (.inr z)).length = 2 := rfl
  have mass : (∑ i, (rows i).length) = M := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    unfold main at mainLen
    simp only [mainLen,armLen,portLen,sum_const,card_univ,smul_eq_mul,add_assoc]
    rfl
  have count : Fintype.card (p.Index d) = G+A+H := by
    rw [Fintype.card_sum,Fintype.card_sum]
  have positive : 0 < G := Fintype.card_pos
  have arms : A*(d*d) = 2*N*G := by
    simpa only [Nat.card_eq_fintype_card] using support_count N d
  have ports : H*d = 2*t*G := by
    simpa only [Nat.card_eq_fintype_card] using p.port_count d
  obtain ⟨cheap,lo,hi⟩ := budget rfl g.big ratio fit tail (by omega : t ≤ N+1)
    positive arms ports (rfl : M = G*(N+1)+(A*(2*d)+H*2)) count
  have big := g.big
  have size (i : p.Index d) : 2 ≤ (rows i).length := by
    rcases i with (x|y)|z
    · exact le_trans (by omega : 2 ≤ N+1) (mainLen x).ge
    · rw [armLen];omega
    exact (portLen z).ge
  refine certificate (rows := rows) g (by omega) size p.nodup (p.free d)
    (fun {_ _ _ _} ne => linear ne) p.safe mass lo hi ?_
  intro T cap half
  exact totals T positive
    (fun x => half _ (mainLen x) (p.realizes pos len ends cost x))
    (fun y => (cap _).trans_eq (congrArg (r*·) (armLen y)))
    (fun z => (cap _).trans_eq (congrArg (r*·) (portLen z))) rfl cheap

end OnlineReachabilityPreservers.WindowStrip.Pattern
