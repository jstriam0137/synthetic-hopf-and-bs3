From HoTT Require Import Basics Types.
Require Import FlagCells.
Require ColoredCaps FlagDrawingRelabel.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module FlagDrawingBack.
Local Notation point:=ColoredCaps.ColoredCaps.flag_point.
Section Back.
Context {K P:FlagPresentation}(p:K=P){Y:Type}.
Local Notation forward:=(equiv_path _ _ (ap flag_realization p)).
Local Notation back:=(equiv_path _ _ (ap flag_realization p^)).
Definition returns (x:flag_realization P):forward(back x)=x.
Proof. destruct p. reflexivity. Defined.
Definition lift (f:flag_realization K->Y)(g:flag_realization P->Y)
 (h:g o forward==f)(x:flag_realization P):g x=f(back x):=
 ap g (returns x)^ @ h(back x).
Definition forward_point (v:flag_vertex K)(w:flag_vertex P)(q:transport flag_vertex p v=w):
 forward(point K v)=point P w.
Proof. destruct p,q. reflexivity. Defined.
Definition back_point (v:flag_vertex K)(w:flag_vertex P)(q:transport flag_vertex p v=w):
 back(point P w)=point K v:=ap back (ap (point P) q)^ @ ColoredCaps.ColoredCaps.point_back p v.
End Back.
Definition at_point {K P:FlagPresentation}(p:K=P){Y:Type}
 (f:flag_realization K->Y)(g:flag_realization P->Y)
 (h:g o equiv_path _ _ (ap flag_realization p)==f)
 (v:flag_vertex K)(w:flag_vertex P)(q:transport flag_vertex p v=w):
 lift p f g h (point P w) @ ap f (back_point p v w q)=
   ap g (forward_point p v w q)^ @ h(point K v).
Proof.
 destruct p,q. cbn [lift returns back_point forward_point ColoredCaps.ColoredCaps.point_back ap inverse].
 apply concat_p1.
Defined.
End FlagDrawingBack.
