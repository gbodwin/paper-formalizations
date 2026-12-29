import GateIndex
namespace GraphRegularity.Gate
@[simp] theorem table_cons (w : ℕ) (x : ℚ) (l : List ℚ) :
    table w (x::l) = record w x ++ table w l := rfl
theorem seekTrace (w : ℕ) (l : List ℚ) (u r : Store) :
    Trace fetch (l.length*(w+1)) (.seek l.length (table w l ++ u) r [] [])
      (.seek 0 u ((table w l).reverse ++ r) [] []) := by
  induction l generalizing r with
  | nil => simp only [List.length_nil,zero_mul]; exact .refl _
  | cons x l ih =>
    rw [List.length_cons,show (l.length+1)*(w+1) = w+(l.length*(w+1)+1) by ring]
    simp only [table_cons,record,List.reverse_append,List.reverse_cons,
      List.append_assoc,List.singleton_append]
    exact (skipDigits _ _ _ _ _ _).trans (.cons rfl (ih _))

def readCost (w k : ℕ) := 2*((k+1)*(w+1))+1
def beginRead (k : ℕ) (s : Store) := Fetch.seek k s [] [] []

theorem lookup (w : ℕ) (l : List ℚ) (x : ℚ) (t : List ℚ) :
    Trace fetch (readCost w l.length) (beginRead l.length (table w (l ++ x::t)))
      (.out (table w (l ++ x::t)) (word w x)) := by
  let u := table w t
  let v := record w x
  let p := table w l
  have ht : table w (l ++ x::t) = p ++ (v ++ u) := by
    simp only [p,v,u,table,List.flatMap_append,List.flatMap_cons]
  have a := seekTrace w l (v ++ u) []
  have b := readDigits w x.num.natAbs x.den (.inl (decide (x.num < 0))::u) p.reverse [] []
  have c := restoreTrace u (p ++ v).reverse (word w x)
  rw [List.length_reverse,List.reverse_reverse,List.append_assoc] at c
  rw [List.append_nil] at a
  simp only [List.append_nil] at b
  have d : Trace fetch (w + ((p ++ v).length+1+1))
      (.seek 0 (v ++ u) p.reverse [] []) (.out (p ++ (v ++ u)) (word w x)) := by
    simp only [v,record,List.reverse_append,List.reverse_singleton,List.append_assoc,
      List.singleton_append] at c ⊢
    exact b.trans (.cons rfl c)
  rw [ht,show readCost w l.length = l.length*(w+1)+(w+((p ++ v).length+1+1)) by
    simp only [p,v,readCost,record,List.length_append,table_length,digits_length,List.length_cons,
      List.length_nil]
    ring]
  exact a.trans d
end GraphRegularity.Gate
