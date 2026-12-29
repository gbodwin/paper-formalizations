import Amplification.Product
open SimpleGraph Finset
namespace Amplification.Product
open scoped Classical
noncomputable section
variable {V : Type*} {k : ℕ} {T : Finset V}

abbrev Layer (T : Finset V) (k : ℕ) := Σ i : Fin k, Context T i × V
abbrev Bridge (T : Finset V) (k : ℕ) := Fin (k*k) × (Fin k → T)
def decode : Layer T k ⊕ Bridge T k → Node T k
  | .inl ⟨i,c,v⟩ => copy i c v
  | .inr (d,z) => port d z

lemma onto : Function.Surjective (decode (T := T) (k := k)) := by
  rintro ⟨w,⟨i,c,v,rfl⟩|⟨d,z,rfl⟩⟩
  · exact ⟨.inl ⟨i,c,v⟩,rfl⟩
  · exact ⟨.inr (d,z),rfl⟩

instance nodes [Fintype V] : Fintype (Node T k) := Fintype.ofSurjective decode onto

lemma context_count (i : Fin k) :
    Fintype.card (Context T i) = T.card ^ (k-1) := by
  rw [Fintype.card_fun, Fintype.card_coe]
  congr 1
  rw [Fintype.card_subtype_compl (fun j => j = i)]
  simp

lemma node_bound [Fintype V] :
    Fintype.card (Node T k) ≤ k * (T.card^(k-1) * Fintype.card V) + k*k * T.card^k := by
  apply (Fintype.card_le_of_surjective decode onto).trans
  simp [Layer,Bridge,Fintype.card_sigma]

lemma ports_inj (d : Fin (k*k)) : Function.Injective (port (T := T) d) := by
  intro u v h
  funext i
  exact Subtype.ext (congrArg (fun w => (lay T k).x w i) h)

lemma nodes_lower [Fintype V] (i : Fin k) :
    T.card^(k-1) * Fintype.card V ≤ Fintype.card (Node T k) := by
  let f (p : Context T i × V) := copy i p.1 p.2
  have hinj : Function.Injective f := by
    rintro ⟨c,v⟩ ⟨c',v'⟩ he
    change copy i c v = copy i c' v' at he
    apply Prod.ext
    · funext j
      apply Subtype.ext
      simpa only [copy_off _ _ _ _ j.property] using congrArg (fun w => (lay T k).x w j.val) he
    · simpa only [copy_x] using congrArg (fun w => (lay T k).x w i) he
  simpa only [Fintype.card_prod,context_count] using Fintype.card_le_of_injective f hinj
end
end Amplification.Product
