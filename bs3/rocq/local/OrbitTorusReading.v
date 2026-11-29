From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Colimits Require Import Pushout.
From HoTT.Homotopy Require Import HSpace HSpaceS1 Hopf Join Suspension.
From HoTT.Spaces Require Import Spheres.
Require Import ProjectivePlane CoverSpan BundleConnectivity FiniteOrbitDelooping TorusHopfCoordinates.
Require QuaternionicMaximalTorus QuaternionicTorusAction QuaternionicTorusDescent SuspendedComplexHopf HopfStage.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module OrbitTorusReading.
Module A := QuaternionicTorusAction.QuaternionicTorusAction.
Module F := QuaternionicMaximalTorus.QuaternionicMaximalTorus.
Module S := SuspendedComplexHopf.SuspendedComplexHopf.
Module D := QuaternionicTorusDescent.QuaternionicTorusDescent.

Section Surface.
Context `{Univalence}.
Let theta := phase_coordinate.
Definition surface : sig A.fiber <~> psphere@{Set} 2 :=
  (equiv_fibration_replacement (@tr 2 (Sphere@{Set} 2)))^-1 oE equiv_functor_sigma_id joined_phase.
Let proj_beta (k:A.K)(j:A.fiber k) : surface (k;j)=(joined_phase k j).1.
Proof.
  change ((equiv_fibration_replacement (@tr 2 (Sphere@{Set} 2)))^-1
    (k;joined_phase k j) = (joined_phase k j).1).
  destruct (joined_phase k j) as [a p]. destruct p. reflexivity.
Defined.
Local Opaque joined_phase phase_coordinate pequiv_hopf_total_join.
Definition projection_at (x:psphere@{Set} 3) : surface (point A.K; A.coordinate theta x)=S.eta x.
Proof.
  refine (proj_beta _ _ @ _).
  exact (joined_phase_preserves_projection (HopfStage.join_circles_sphere3^-1 x)).
Defined.
End Surface.

Section Orbit.
Universe u v. Constraint Set < u. Constraint u < v.
Local Notation chart := (torus_join_chart@{u u u Set Set Set Set Set Set v Set Set Set Set Set Set Set Set Set Set u Set Set Set Set Set Set Set u Set u Set v u Set Set Set Set Set u Set Set Set Set Set Set Set Set u Set u Set Set Set Set Set Set Set Set Set u Set u Set Set Set Set Set Set Set Set Set u Set u Set u u Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set u Set u Set Set Set Set Set Set Set Set Set u Set u Set Set Set Set Set Set Set Set Set u Set u Set u u Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set u Set u Set}).
Local Notation corner := (torus_join_at_origin@{u u u Set Set Set Set Set Set v Set Set Set Set Set Set Set Set Set Set u Set Set Set Set Set Set Set u Set u Set v u Set Set Set Set Set u Set Set Set Set Set Set Set Set u Set u Set Set Set Set Set Set Set Set Set u Set u Set Set Set Set Set Set Set Set Set u Set u Set u u Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set u Set u Set Set Set Set Set Set Set Set Set u Set u Set Set Set Set Set Set Set Set Set u Set u Set u u Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set u Set u Set u}).
Local Notation RP := real_projective_plane@{u Set Set Set Set Set Set Set Set Set Set}.
Context `{Univalence} {X Y Z W : Type@{u}} (f:X->Y) (g:X->Z)
  (tf:IsTruncMap 1 f) (tg:IsTruncMap 1 g)
  (l:Pushout@{u u u u} f g -> RP) (r:Pushout f g -> W)
  (ly:IsTruncMap 1 (l o pushl)) (lz:IsTruncMap 1 (l o pushr))
  (ry:IsTruncMap 1 (r o pushl)) (rz:IsTruncMap 1 (r o pushr)).
Let B := orbit_diagram_base@{u v} f g tf tg l r.
Let P := orbit_diagram_family f g tf tg l r ly lz ry rz.
Let t := F.torus f g tf tg l r.
Context (ct:Contr (Pushout l r)).
Let cp:=@contr_equiv' _ _ (orbit_diagram_total f g tf tg l r ly lz ry rz)^-1 ct.
Let theta:=phase_coordinate@{Set Set Set Set Set Set Set Set u Set u Set u}.
Let evaluate (k:A.K) : (point B=t k) <~> P (t k) := F.transport_equivalence P cp (t k).
Let pe:=[P (point B), dpoint P].
Let orig : pe <~>* psphere@{Set} 3 := projective_plane_connected_cover@{Set Set Set Set Set Set Set v Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set u Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set u Set Set Set Set Set Set Set Set Set Set u Set u Set}.
Let pts:=loops_of_contractible_bundle P cp.
Let e:psphere@{Set} 3 <~>* loops B := (orig o*E pts)^-1*.

Definition read (k:A.K)(j:A.fiber k) : point B=t k := (evaluate k)^-1 (chart k j).

Local Opaque joined_phase phase_coordinate shift_phase calibrate_phase pequiv_hopf_total_join equiv_join_sphere.
Let join0:=pequiv_hopf_total_join@{u Set Set Set Set Set Set Set} (psphere@{Set} 1).
Local Opaque cover2_equiv conn_point_elim ProjectivePlane.connected_cover_comparison.
Let right_chart (x:psphere@{Set} 3) :
  orig (chart (point A.K) (A.coordinate theta x))=x.
Proof.
  pose (j:=HopfStage.join_circles_sphere3^-1 x).
  pose (u0:=join0^-1 j).
  pose (h:=corner u0).
  let hh:=type of h in lazymatch hh with context [@cover2_equiv _ _ ?R _ _ _]=>unify R (pointed_type RP) end.
  pose (hj:=eisretr join0 j).
  refine (ap (fun z=>orig (chart (point A.K) (functor_join theta theta z))) hj^ @ _).
  pose (back:=ap HopfStage.join_circles_sphere3 hj @ eisretr HopfStage.join_circles_sphere3 x).
  exact (h @ back).
Defined.

Definition read_at (x:psphere@{Set} 3) : read (point A.K) (A.coordinate theta x) @ 1 = e x.
Proof.
  refine (concat_p1 _ @ _). apply (equiv_inj (orig o*E pts)).
  exact (ap orig (eisretr (evaluate (point A.K)) _) @ right_chart x @ (eisretr (orig o*E pts) x)^).
Defined.
Definition factor := D.factor e (point A.K) t 1 A.fiber read (A.coordinate theta) read_at
  (A.left_action theta) (A.action_at theta) surface projection_at.
Definition square := D.square e (point A.K) t 1 A.fiber read (A.coordinate theta) read_at
  (A.left_action theta) (A.action_at theta) surface projection_at.
Let through : psphere@{Set} 3 -> psphere@{Set} 2 -> loops B := ltac:(
  let q:=type of factor in lazymatch q with
  | forall a x, _ = ?fn a (?eta0 x) => exact fn end).
Definition factorization :
  {k : psphere@{Set} 3 -> psphere@{Set} 2 -> loops B &
     forall a x, S.middle_difference e a x = k a (S.eta x)} := (through;factor).
End Orbit.
Section Historical.
Local Opaque S.middle_difference S.eta D.C.difference projective_plane_connected_cover loops_of_contractible_bundle orbit_diagram_total orbit_diagram_family orbit_diagram_base.
Universe u v. Constraint Set < u. Constraint u < v.
Local Notation RP := real_projective_plane@{u Set Set Set Set Set Set Set Set Set Set}.
Context `{Univalence} {X Y Z W : Type@{u}} (f:X->Y) (g:X->Z)
  (tf:IsTruncMap 1 f) (tg:IsTruncMap 1 g)
  (l:Pushout@{u u u u} f g -> RP) (r:Pushout f g -> W)
  (ly:IsTruncMap 1 (l o pushl)) (lz:IsTruncMap 1 (l o pushr))
  (ry:IsTruncMap 1 (r o pushl)) (rz:IsTruncMap 1 (r o pushr)).

Context (ct:Contr (Pushout l r)).
Let package:=@orbit_diagram_delooping@{u v v Set u v Set Set Set Set Set Set u Set Set Set Set Set Set Set u Set u Set} H X Y Z W f g tf tg l r ly lz ry rz ct.
Let ep := (snd package.2)^-1*.
Definition historical_factorization :
  {k : psphere@{Set} 3 -> psphere@{Set} 2 -> loops package.1 &
     forall a x, S.middle_difference ep a x = k a (S.eta x)}.
Proof.
  pose (q:=@factorization@{u v v v v u v u Set Set Set Set u Set u Set Set Set Set Set u Set u Set Set Set Set Set u Set u Set Set Set Set Set u Set u Set Set Set Set Set u Set u Set Set Set Set Set u Set u Set Set Set Set Set u Set u Set Set Set Set Set u Set u Set Set Set Set Set u Set u Set Set Set Set Set u Set u Set Set Set Set Set u Set u Set Set Set Set Set u Set u Set Set Set Set Set Set Set Set Set u Set u Set Set Set Set Set Set Set Set Set u Set u Set Set Set Set Set Set Set Set Set u Set u Set Set Set Set Set Set Set Set Set u Set u Set} H X Y Z W f g tf tg l r ly lz ry rz ct). exact q.
Defined.
Definition historical_square := S.difference_square ep historical_factorization.1 historical_factorization.2.
End Historical.
End OrbitTorusReading.
