(** The pole paths and the stationary axis of the motion built from
    the signed column on each closed cone. *)
From HoTT Require Import Basics Types Homotopy.Join Homotopy.Join.TriJoin.
Require CDNormalizerProjectiveSweep.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerProjectivePoles.
Module P:=CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.
Section Marks.
Context `{Funext}(A:Type@{Set})(f:A->A)(h:functor_join f f==idmap)(B:Type@{Set}).
Local Instance closed_cone:Contr (Join (Join A A) Unit):=P.S.cone A.
Definition left (a b:A)(w:h(joinl a)=zigzag (f a) a b):
  P.sweep A f h B (join1 a)=join12 (f a) b @ (join12 a b)^.
Proof.
  refine (P.pole A f h B a @ ap (ap (P.S.P.plane A A B)) w @ _).
  unfold zigzag. rewrite ap_pp,ap_V. exact
    (Join_rec_beta_jglue join1 join2 join12 (f a) b @@
       ap inverse (Join_rec_beta_jglue join1 join2 join12 a b)).
Defined.
Definition axis (k:B):P.sweep A f h B (join3 k)=1.
Proof.
  refine (ap pr1 (P.restricts A f h B k (joinr tt)) @ _).
  change (ap (P.S.read_map A B k) ((P.S.drawing A f h (joinr tt)).1)=1).
  assert (a:(P.S.drawing A f h (joinr tt)).1=1) by apply path_ishprop.
  exact (ap (ap (P.S.read_map A B k)) a).
Defined.
End Marks.
End CDNormalizerProjectivePoles.
