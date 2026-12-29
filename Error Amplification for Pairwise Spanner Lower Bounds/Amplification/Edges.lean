import Amplification.Amplify
open SimpleGraph Finset
namespace Amplification.Product
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {k : ℕ} {T : Finset V}

theorem edges_upper (G : SimpleGraph V) (T : Finset V) (k : ℕ) :
    (graph G T k).edgeFinset.card ≤
      k * (T.card^(k-1) * G.edgeFinset.card) + k*k * T.card^k := by
  let L := Σ i : Fin k, Context T i × G.edgeFinset
  let f : L ⊕ Bridge T k → Sym2 (Node T k)
    | .inl ⟨i,c,e⟩ => Sym2.map (copy i c) e.val
    | .inr (d,z) => if h : d.val+1 < k*k then s(port d z,port ⟨d.val+1,h⟩ z)
        else s(port d z,port d z)
  have covers (a b) (h : Link G T k a b) : s(a,b) ∈ univ.image f := by
    rcases h with ⟨z,d,d',hd,rfl,rfl⟩|⟨i,c,u,v,e,rfl,rfl⟩
    · refine mem_image.mpr ⟨.inr (d,z),mem_univ _,?_⟩
      have hlt : d.val+1 < k*k := hd.symm ▸ d'.isLt
      simp only [f,hlt,dite_true]
      rw [show (⟨d.val+1,hlt⟩ : Fin (k*k)) = d' from Fin.ext hd]
    · exact mem_image.mpr ⟨.inl ⟨i,c,⟨s(u,v),mem_edgeFinset.mpr e⟩⟩,mem_univ _,rfl⟩
  have sub : (graph G T k).edgeFinset ⊆ univ.image f := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      have he' : (graph G T k).Adj a b := mem_edgeFinset.mp he
      rcases ((fromRel_adj ..).mp he').2 with h|h
      · exact covers a b h
      · rw [Sym2.eq_swap]; exact covers b a h
  apply ((card_le_card sub).trans card_image_le).trans
  simp only [L,Bridge,card_univ,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,context_count,
    Fintype.card_coe,Fintype.card_fin,sum_const,smul_eq_mul]
  simp only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,le_refl]

end
end Amplification.Product
