From HoTT Require Import Basics Types Pointed Truncations.
Require TopKernelArithmetic.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module PrimitiveRestrictions.
Section Geometry.
Context `{Funext}{T A B:Type}(u:A->T)(v:B->T)(X:pType).
Local Notation W:=(ChamberSlides.ChamberSlides.weight X).
Local Notation z:=(ChamberCollection.ChamberCollection.zero X).
Local Notation add:=(ChamberCollection.ChamberCollection.plus X).
Local Notation pow:=(TopKernelArithmetic.TopKernelArithmetic.times X).
Context (t:W->T->X)(a:W->A->X)(b:W->B->X)
 (gen:forall g,merely {w:W & g=t w})(ia:forall x y,a x=a y->merely(x=y))(ib:forall x y,b x=b y->merely(x=y))
 (t0:t z=const(point X))(a0:a z=const(point X))(b0:b z=const(point X))
 (da:forall w,merely(t w o u=a(pow 3 w)))(db:forall w,merely(t w o v=b(pow 4 w))).
Definition joint (g:T->X)(left:g o u=const(point X))(right:g o v=const(point X)):
 merely (g=const(point X)).
Proof.
 pose proof(gen g) as h. strip_truncations. destruct h as [w hg].
 pose proof(da w) as la. pose proof(db w) as lb. strip_truncations.
 pose proof(ia _ _ (la^ @ ap (fun f=>f o u) hg^ @ left @ a0^)) as ma.
 pose proof(ib _ _ (lb^ @ ap (fun f=>f o v) hg^ @ right @ b0^)) as mb.
 strip_truncations. assert(p:w=z).
 { refine ((WeightFold.WeightFold.unitr X w)^ @ ap (add w) ma^ @ mb). }
 exact(tr(hg @ ap t p @ t0)).
Defined.
End Geometry.
End PrimitiveRestrictions.
