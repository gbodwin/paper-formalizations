import EpicFail.Forced
noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] [Fintype V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {h m D j d : ℕ}

def unitCost (h m : ℕ) := (h+1)*((m+1)*((2*h+1+1)*2))^h
def positionCost (h m D : ℕ) :=
  (unitCost h m)^2 * D^(2*h-2) + 2 * unitCost h m * D^(2*h-1)

def pack (u v x y : V) (p : (List V × List V) × List V × List V) :=
  (spine u v p.1.1 p.2.1,spine x y p.1.2 p.2.2)

theorem position (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r (2*h+1) B) (sparse : ∀ a ∈ H, (partners B a).card ≤ m)
    (bound : ∀ u, (incident H u).card ≤ D) (pos : 0 < h)
    (u v x y : V) (sum : j+d = 2*h-2) :
    ∃ S : Finset (List V × List V), S.card ≤ positionCost h m D ∧
      ∀ l t a b, SCUM H r B h u v l t → s(x,y) ∈ insert s(u,v) (partners B s(u,v)) →
        Within H x a → Within H y b → a.length = j+1 → b.length = d+1 →
        l.getLastD u = a.getLastD x → t.getLastD v = b.getLastD y →
        spine u v l t ≠ spine x y a b → (spine u v l t,spine x y a b) ∈ S := by
  obtain ⟨A,hA,mA⟩ := leg_count simple hi hd sparse bound u x (le_refl _) j
  obtain ⟨B',hB,mB⟩ := leg_count simple hi hd sparse bound v y (le_refl _) d
  obtain ⟨C,hC,mC⟩ := walks bound u h
  obtain ⟨E,hE,mE⟩ := walks bound v h
  let L := if j+1 = h then C.image (fun l => (l,l)) else ∅
  let R := if d+1 = h then E.image (fun t => (t,t)) else ∅
  let M := unitCost h m
  change A.card ≤ M*D^j at hA
  change B'.card ≤ M*D^d at hB
  have cap : (A ×ˢ B').card ≤ M^2*D^(2*h-2) := by
    rw [Finset.card_product,← sum,pow_add,sq]
    exact (Nat.mul_le_mul hA hB).trans (by apply le_of_eq; ring)
  have left : (L ×ˢ B').card ≤ M*D^(2*h-1) := by
    rw [Finset.card_product]
    unfold L
    split
    · rw [show 2*h-1 = h+d by omega,pow_add]
      exact (Nat.mul_le_mul (Finset.card_image_le.trans hC) hB).trans (by apply le_of_eq; ring)
    · simp
  have right : (A ×ˢ R).card ≤ M*D^(2*h-1) := by
    rw [Finset.card_product]
    unfold R
    split
    · rw [show 2*h-1 = j+h by omega,pow_add]
      exact (Nat.mul_le_mul hA (Finset.card_image_le.trans hE)).trans (by apply le_of_eq; ring)
    · simp
  refine ⟨((A ×ˢ B') ∪ ((L ×ˢ B') ∪ (A ×ˢ R))).image (pack u v x y),?_,?_⟩
  · refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add cap ((Finset.card_union_le _ _).trans (Nat.add_le_add left right))).trans ?_))
    unfold positionCost
    unfold M
    exact le_of_eq (by ring)
  intro l t a b hp he ia ib ha hb eq eq' ne
  obtain ⟨⟨il,it⟩,_,_,la,lb⟩ := both_legs pos hp he ia ib eq eq'
  rw [ha] at la
  rw [hb] at lb
  refine Finset.mem_image.mpr ⟨((l,a),(t,b)),?_,rfl⟩
  simp only [Finset.mem_union,Finset.mem_product]
  rcases la with ⟨rfl,rfl⟩ | pa <;> rcases lb with ⟨rfl,rfl⟩ | pb
  · exact (ne rfl).elim
  · refine .inr (.inl ⟨?_,mB _ _ pb⟩)
    simp only [L,ha.symm.trans hp.left,ite_true]
    exact Finset.mem_image.mpr ⟨l,mC l hp.left il,rfl⟩
  · refine .inr (.inr ⟨mA _ _ pa,?_⟩)
    simp only [R,hb.symm.trans hp.right,ite_true]
    exact Finset.mem_image.mpr ⟨t,mE t hp.right it,rfl⟩
  · exact .inl ⟨mA _ _ pa,mB _ _ pb⟩
end EpicFail.Odd
