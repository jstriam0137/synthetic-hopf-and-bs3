From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.Spaces.BAut Require Import Bool.
From HoTT.Universes Require Import BAut TruncType.
From HoTT.WildCat Require Import Core Equiv Universe.
Require Import ProjectivePlane UniversalAxis PolygonPolarChart.

Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module FlagAngleTransport.
Section Angles.
Context `{Univalence}.
Definition based (T:two_point_sets) : polar_base := (T;point (polar_coeff T)).
Definition angle (T:two_point_sets)(f:T.1<~>T.1):Join Bool T.1 <~> polar_circle (based T) :=
  pointed_equiv_equiv (polar_radius T) oE (emap Susp f)^-1 oE equiv_join_susp T.1.
Definition canonical (T:two_point_sets) := angle T (polar_swap T).
Definition radius_for_swap (Z:BAut@{Set _} Bool)(perm:Z<~>Z)(h:negb_baut_bool Z == perm) :
  angle (polar_labels Z) perm = canonical (polar_labels Z).
Proof.
  refine (ap (angle (polar_labels Z)) _). apply path_equiv,path_forall.
  intro s. exact ((h s)^ @ (polar_label_swap Z s)^).
Defined.

Context {T U:two_point_sets}(p:T=U).
Local Definition labels (t:two_point_sets):Type:=t.1.
Definition labels_change := transport labels p.
Definition transported_join (x:Join Bool T.1):
  transport (fun t:two_point_sets=>Join Bool t.1) p x = functor_join idmap labels_change x.
Proof. unfold labels_change. destruct p. exact (functor_join_idmap x)^. Defined.
Definition transported_angle (x:Join Bool T.1) :
  transport polar_circle (ap based p) (canonical T x) = canonical U (functor_join idmap labels_change x).
Proof.
  unfold labels_change. destruct p. exact (ap (canonical T) (functor_join_idmap x)^).
Defined.
Definition transported_sphere (x:Join T.1 (Join Bool T.1)):
  transport polar_sphere (ap based p) (functor_join idmap (canonical T) x) =
   functor_join idmap (canonical U) (functor_join labels_change (functor_join idmap labels_change) x).
Proof.
  unfold labels_change. destruct p. cbn [transport ap]. refine (ap (functor_join idmap (canonical T)) _).
  refine ((functor_join_idmap x)^ @ _).
  exact (functor2_join (fun _=>1) (fun v=>(functor_join_idmap v)^) x).
Defined.
End Angles.
End FlagAngleTransport.
