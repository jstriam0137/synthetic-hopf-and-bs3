From HoTT Require Import Basics Types.
From HoTT.Spaces Require Import Circle.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module FlagCarrierBoundary.
Local Definition around {Y:Type}{x y z a b c:Y}
 (u:x=a)(v:y=b)(w:z=c)(i:x=y)(j:y=z)(k:x=z)
 (p:a=b)(q:b=c)(r:a=c)
 (h:i @ v=u @ p)(n:j @ w=v @ q)(m:k @ w=u @ r) :
 (i @ j @ k^) @ u = u @ (p @ q @ r^).
Proof.
 destruct u,v,w. rewrite !concat_p1,!concat_1p in *.
 destruct h,n,m. reflexivity.
Defined.

Section Triangle.
Context {G F Y:Type}(graph:G->Y)(render:F->Y)
 {x y z:G}(i:x=y)(j:y=z)(k:x=z)
 {a b c:F}(p:a=b)(q:b=c)(r:a=c)
 (u:graph x=render a)(v:graph y=render b)(w:graph z=render c)
 (first:ap graph i @ v=u @ ap render p)
 (last:ap graph j @ w=v @ ap render q)
 (long:ap graph k @ w=u @ ap render r).
Local Notation word := (i @ j @ k^).
Local Notation lifted := (p @ q @ r^).
Local Definition read_word {A B:Type}(f:A->B){a0 a1 a2:A}(i0:a0=a1)(i1:a1=a2)(i2:a0=a2):
 ap f (i0 @ i1 @ i2^) = ap f i0 @ ap f i1 @ (ap f i2)^.
Proof. rewrite !ap_pp,ap_V. reflexivity. Defined.
Definition triangle : ap graph word @ u=u @ ap render lifted.
Proof.
 exact (whiskerR (read_word graph i j k) u @ around u v w _ _ _ _ _ _ first last long @
  whiskerL u (read_word render p q r)^).
Defined.

(** Each of the three edges is lifted separately, with fixed endpoint
    gauges. This recovers the entire parametrized attaching circle. *)
Context (raw:x=x)(equals:raw=word).
Definition lift : Circle->F := Circle_rec F a lifted.
Definition on_circle : graph o Circle_rec G x raw == render o lift.
Proof.
 snapply Circle_ind. 1:exact u.
 refine (@transport_paths_FlFr _ _ (graph o Circle_rec G x raw) (render o lift) _ _ _ _ @ _).
 apply moveR_Vp_p_inv.
 refine (whiskerR (ap_compose (Circle_rec G x raw) graph loop @
    ap (ap graph) (Circle_rec_beta_loop G x raw @ equals)) _ @ triangle @ _).
 exact (whiskerL u ((ap (ap render) (Circle_rec_beta_loop F a lifted))^ @ (ap_compose lift render loop)^)).
Defined.
Definition at_corner : on_circle Circle.base=u:=1.
End Triangle.
End FlagCarrierBoundary.
