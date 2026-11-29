From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Spaces Require Import Spheres.
Require SphereUniverses QuaternionicMultiplicationComparison SuspendedComplexHopf.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Module MixedQuaternionicObstruction.
Module Q := QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.
Module S := SuspendedComplexHopf.SuspendedComplexHopf.

(** Pointed equivalences induce equivalences of iterated loop types even
    when the two carriers live in different universes. *)
Local Definition carry_refl {V:Type} {a b:V} (p:a=b) :
  transport (fun v:V=>v=v) p (idpath a)=idpath b.
Proof. destruct p. reflexivity. Defined.
Local Definition carry_square {V:Type} {a b:V} (p:a=b) (z:a=a) (h:z@z=1) :
  transport (fun v:V=>v=v) p z @ transport (fun v:V=>v=v) p z=1.
Proof. destruct p. exact h. Defined.
Local Definition take_loop@{u v +} {A:pType@{u}} {B:pType@{v}} (e:A <~>* B) :
  loops@{u} A <~>* loops@{v} B.
Proof.
  snapply Build_pEquiv'.
  - exact (equiv_transport (fun b:B=>b=b) (point_eq e) oE equiv_ap' e _ _).
  - apply carry_refl.
Defined.
Local Definition take_square@{u v +} {A:pType@{u}} {B:pType@{v}} (e:A <~>* B)
  (z:loops A) (h:z@z=1) : take_loop e z @ take_loop e z=1.
Proof.
  apply carry_square. exact ((ap_pp e z z)^ @ ap (ap e) h).
Defined.
Local Fixpoint take_loops@{u v +} (n:nat) {A:pType@{u}} {B:pType@{v}} (e:A <~>* B) :
  iterated_loops@{u} n A <~>* iterated_loops@{v} n B :=
  match n with O => e | S k=>take_loop (take_loops k e) end.

Local Definition take_loops_square@{u v +} (n:nat) {A:pType@{u}} {B:pType@{v}} (e:A <~>* B)
 (z:iterated_loops n.+1 A) (h:z@z=1) :
 take_loops n.+1 e z @ take_loops n.+1 e z=1 :=
 take_square (take_loops n e) z h.
Local Opaque SphereUniverses.SphereUniverses.resize Q.coordinates Q.difference take_loops.
Section Comparison.
Universe sphere_level base_level.
Context `{Univalence} {B:pType@{base_level}} (e:psphere@{sphere_level} 3 <~>* loops B).
Local Notation small := (psphere@{sphere_level} 3).
Local Notation large := (psphere@{base_level} 3).
Let r : large <~>* small := SphereUniverses.SphereUniverses.resize 3.
Let large_e : large <~>* loops B := e o*E r.
Local Notation d := (Q.difference e).
(** Reindex the arguments of the given small-sphere difference. Its values
    still use the original multiplication and pointed loop coordinate. *)
Let row (a:large) : large ->* loops B := Q.row e (r a) o* r.
Let at_origin : row (point large)=pconst.
Proof.
  apply Q.based_null. intro x.
  exact (ap (fun y=>d y (r x)) (point_eq r) @ Q.left_unit e (r x)).
Defined.
Let curried : large ->* (large ->** loops B) := Build_pMap row at_origin.
Let power := @S.binary_square H B large_e curried.
(** Share the coordinate equivalence, including its inferred universe instance,
    between the null criterion and the squaring calculation. *)
Let read := ltac:(let t:=type of power in
  lazymatch t with context[?k ?h ?b large_e]=>exact (k h b large_e) end).
Let small_loops := take_loops 6 r.
Definition obstruction : iterated_loops 6 small := small_loops (read curried).
Local Definition along_equiv@{u v +} {X:pType@{u}} {Y:pType@{v}}
  (E:X <~>* Y) (x:X) : (x=point X) <~> (E x=point Y) :=
  equiv_concat_r (point_eq E) _ oE equiv_ap' E _ _.
Local Definition at_each (vanishes:obstruction=1) : forall a x,d a x=1.
Proof.
  pose (p:=(along_equiv small_loops _)^-1 vanishes).
  pose (q:=(along_equiv read curried)^-1 p).
  intros a x.
  refine ((ap011 d (eisretr r a) (eisretr r x))^ @ _).
  exact (ap (fun g:large ->* (large ->** loops B)=>g (r^-1 a) (r^-1 x)) q).
Defined.
Definition criterion : (obstruction=1) <-> Q.agreement e.
Proof.
  split.
  - intros h a x. apply (equiv_inj e).
    refine (_ @ (Q.C.preserves e a x)^).
    apply moveL_M1. exact (at_each h a x).
  - intro h. apply (along_equiv small_loops _), (along_equiv read curried).
    apply Q.based_null. intro a. apply Q.based_null. intro x.
    exact (Q.cancel (ap e (h (r a) (r x)) @ Q.C.preserves e (r a) (r x))).
Defined.
Let evaluates (a x:large) : curried a x=d (r a) (r x) := 1.
Local Definition square_input (sq:forall a x, d a x @ d a x=1) (a x:large) :
  curried a x @ curried a x=1 := (evaluates a x @@ evaluates a x) @ sq (r a) (r x).
Definition obstruction_square (sq:forall a x,d a x @ d a x=1) :
  obstruction @ obstruction=1.
Proof.
  apply (take_loops_square 5 r).
  pose (h:=power (square_input sq)).
  exact h.
Defined.
Definition difference_class : Pi 6 small := tr obstruction.
Definition class_criterion : (difference_class=point (Pi 6 small)) <-> merely (Q.agreement e).
Proof.
  pose (p:=@equiv_path_Tr _ (-1) _ obstruction (point (iterated_loops 6 small))).
  split.
  - intro h. exact (Trunc_functor (-1) (fst criterion) (p^-1 h)).
  - intro h. exact (p (Trunc_functor (-1) (snd criterion) h)).
Defined.
Local Open Scope mc_mult_scope.
Definition twice_difference_class (sq:forall a x,d a x @ d a x=idpath _) :
  difference_class * difference_class=1 := ap tr (obstruction_square sq).
End Comparison.

Section StrictUniverseTest.
Universe ub.
Constraint Set < ub.
Context `{Univalence} {B:pType@{ub}} (e:psphere@{Set} 3 <~>* loops B).
Local Notation d := (Q.difference e).
Example small_sphere_large_base (sq:forall a x,d a x @ d a x=idpath _) :
  obstruction e @ obstruction e=idpath _ := obstruction_square e sq.
Example small_sphere_large_base_null :
  (obstruction e=idpath _) <-> Q.agreement e := criterion e.
End StrictUniverseTest.
End MixedQuaternionicObstruction.
