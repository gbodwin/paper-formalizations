import TrialSizing
import TrialCosts5
namespace GraphRegularity.Gate.Trial.Growth
open Unary
variable {x y z : Plan}
theorem sqG (a : Good x) : Good (Unary.sq x) := times a a
theorem playG (a : Good x) (b : Good y) : Good (Unary.play x y) :=
  plus (plus b (times a (plus b (num 1)))) a
theorem innerG (a : Good x) (b : Good y) : Good (Unary.inner x y) :=
  plus (times a (sqG (plus (times (times (num 4) a) b) (num 1)))) (num 1)
theorem learnG (a : Good x) (b : Good y) : Good (Unary.learn x y) :=
  plus (plus (plus a b) (times (times (num 4) a) b))
    (playG a (times (innerG a b) (times (times (num 4) a) b)))
theorem readingG (a : Good x) (b : Good y) : Good (Unary.reading x y) :=
  sizeG (times a (plus a (num 1))) b
theorem priceG (a : Good x) (b : Good y) (c : Good z) : Good (Unary.price x y z) :=
  plus (plus (plus (plus (plus (plus (readingG a (sizeG (num 7) b)) b)
    (plus (readingG a (plus b b)) (plus b b))) (sizeG (num 7) b))
    (sizeG (num 5) (learnG a c))) b) c
theorem slateG (a : Good x) (b : Good y) : Good (Unary.slate x y) :=
  plus (plus (plus a (plus b (num 4))) (times (sqG a) (plus (plus b (num 4)) (num 1))))
    (playG a (times (plus (times a (sqG (plus a (num 1)))) (num 1)) a))
theorem tolG (a : Good x) (b : Good y) (c : Good z) : Good (Unary.tolerance x y z) :=
  sizeG (plus (times a (plus a (num 1))) (num 6)) (plus (plus b c) (num 4))
theorem planG (a : Good x) (b : Good y) (c : Good z) : Good (Unary.plan x y z) :=
  precG a (capacityG a (plus (learnG a (times (num 8) c))
    (priceG a (slateG a b) (times (num 8) c))))
theorem standardG : Good standard := planG goodDim goodBound goodFactor
theorem quickG : Good quick := planG goodDim (tolG goodDim goodBound goodFactor) goodFactor
theorem setupG (a : Good x) : Poly (fun p => setupTime x p.1 p.2.1 p.2.2) :=
  g_Trial_Box_join a.2 (g_Trial_Box_join second third)
theorem fullG : Poly (fun p => orderedLocal p.1 p.2.1 p.2.2 + calls p.1) :=
  add (g_Trial_Box_join (setupG standardG) (g_Trial_localTime first second third))
    (g_Trial_calls first)
theorem fastG : Poly (fun p => truncatedLocal p.1 p.2.1 p.2.2 + fastCalls p.1) :=
  add (g_Trial_Box_join (setupG quickG) (g_Trial_fastLocal first second third))
    (g_Trial_fastCalls first)
end GraphRegularity.Gate.Trial.Growth
