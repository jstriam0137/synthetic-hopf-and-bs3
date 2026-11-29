From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.WildCat Require Import Core Universe Equiv.
Require Import ProjectivePlane UniversalAxis FlagAngleTransport AngleAtPoles.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SwappedRayGauge.
Module A:=FlagAngleTransport.FlagAngleTransport.
Module N:=AngleAtPoles.AngleAtPoles.
Definition ap_on_joinr {V W X Y:Type}(left:V->W)(f:X->Y){x x':X}(p:x=x'):
 ap (functor_join left f) (ap joinr p)=ap joinr (ap f p).
Proof. destruct p. reflexivity. Defined.
Section Gauge.
Context `{Univalence}(T:two_point_sets).
Local Notation V:=(trunctype_type T.1).
Let Q:=polar_circle (A.based T).
Context (C:Type)(j:Join Bool V<~>C)(perm:V<~>V).
Let ang:=A.angle T perm.
Let D:=functor_join (idmap:V->V) ang.
Definition gauge (y:C)(b:Bool)(p:j^-1 y=joinl b):
 D (joinr (j^-1 y))=joinr (polar_radius T (N.pole T b)) :=
 ap D (ap joinr p) @ ap joinr (N.endpoint T perm b).
Definition gauge_at (y:C)(b:Bool)(p:j^-1 y=joinl b):
 gauge y b p=ap joinr (ap ang p @ N.endpoint T perm b).
Proof. unfold gauge. rewrite ap_on_joinr, ap_pp. reflexivity. Defined.
Context (tau:V<~>V)(eqp:perm=tau).
Let other:=A.angle T tau.
Definition change (y:C)(b:Bool)(p:j^-1 y=joinl b):
 (ap (fun h:Join Bool V<~>Q=>functor_join (idmap:V->V) (h o j^-1) (joinr y)) (ap (A.angle T) eqp) @
 functor_join_compose (idmap:V->V) j^-1 idmap other (joinr y)) @
 (ap (functor_join (idmap:V->V) other) (ap joinr p) @ ap joinr (N.endpoint T tau b)) = gauge y b p.
Proof. destruct eqp. reflexivity || apply concat_1p. Defined.
Let k:Susp V<~>Join Bool V:=(equiv_join_susp V)^-1.
Let g:Susp V<~>C:=(j oE k) oE emap Susp perm.
Definition north:gauge (j(joinl true)) true (eissect j (joinl true))=
 ap joinr (ap (polar_radius T) (eissect g North)).
Proof. refine (gauge_at _ _ _ @ _). apply ap. symmetry. apply N.north. Defined.
Definition south (y:C)(p:y=j(joinl false)):
 gauge y false (ap j^-1 p @ eissect j (joinl false))=
 ap joinr (ap (polar_radius T) (ap g^-1 p @ eissect g South)).
Proof.
 revert y p. refine (paths_ind_r _ _ _). cbn [ap]. rewrite !concat_1p.
 refine (gauge_at _ _ _ @ _). apply ap. symmetry. apply N.south.
Defined.
End Gauge.
End SwappedRayGauge.
