From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces Require Import Circle.
Require Import FlagCells.
Require FlagDrawingRelabel FlagGraphRelabel SortedFacePasting.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SortedCornerPaths.
Local Notation at_node:=FlagGraphRelabel.FlagGraphRelabel.at_point.
Definition first_of (P:FlagPresentation)(t:flag_triangle P):flag_vertex P:=
 flag_src P (flag_first P t).
Definition first_label {K P:FlagPresentation}(p:K=P)(k:flag_triangle K):
 transport flag_vertex p (first_of K k)=first_of P (transport flag_triangle p k).
Proof. destruct p. reflexivity. Defined.
Definition boundary_base {K P:FlagPresentation}(p:K=P)(k:flag_triangle K):
 FlagDrawingRelabel.FlagDrawingRelabel.boundary p k Circle.base=
 at_node p (first_of K k) @ ap coeq (first_label p k).
Proof. destruct p. reflexivity. Defined.
Definition first_image (P:FlagPresentation){t u:flag_triangle P}(q:t=u):
 ap (fun t=>FlagCells.boundary_loop P(t,Circle.base)) q=ap coeq (ap (first_of P) q).
Proof. destruct q. reflexivity. Defined.
Definition acts {V W X Y:Type}(f:V->X)(g:W->Y)(h:X->Y)(v:V->W)(nodes:forall x,h(f x)=g(v x))
 {x y:V}(p:x=y):ap h (ap f p)=nodes x @ ap g (ap v p) @ (nodes y)^.
Proof. destruct p. cbn. exact ((concat_p1 _ @@ 1) @ concat_pV _)^. Defined.
Definition paste {V X:Type}(hv:IsHSet V)(f:V->X){root_vertex a b c d:V}{k:X}(common:k=f root_vertex)
 (r:root_vertex=a)(s:a=b)(l:root_vertex=c)(t:c=d)(n:b=d):
 ap f n=((common @ ap f r) @ ap f s)^ @ ((common @ ap f l) @ ap f t).
Proof.
 destruct r,s,l,t. assert (e:n=1) by exact (@path_ishprop _ (@istrunc_paths _ _ hv _ _) _ _).
 destruct e^. cbn [ap]. rewrite !concat_p1. exact (concat_Vp _)^.
Defined.
End SortedCornerPaths.
