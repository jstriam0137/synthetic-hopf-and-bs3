(** Fibre charts for the projections of the specified delooping. *)
From HoTT Require Import Basics Types Pointed Truncations HFiber Spaces.Spheres
  Colimits.Pushout Homotopy.Cofiber.
Require QuaternionicConsequences QuaternionicProjectiveSpace SphereUniverses.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Local Notation Q := QuaternionicConsequences.QuaternionicConsequences.quaternionic_hopf.
Local Notation O := QuaternionicConsequences.QuaternionicConsequences.octonionic_projection.

Local Notation D := QuaternionicConsequences.QuaternionicConsequences.D.BS3.
Local Notation loops_coordinate := QuaternionicConsequences.QuaternionicConsequences.D.loop_BS3.
Local Notation line := QuaternionicConsequences.QuaternionicConsequences.HP1.
Local Notation marked := (point (QuaternionicConsequences.QuaternionicConsequences.HP 1)).
Local Notation principal := (QuaternionicConsequences.QuaternionicConsequences.tautological 1).
Local Notation resize := SphereUniverses.SphereUniverses.resize.

Section Coordinates.
  Context {A B X Y : Type} (a : A <~> X) (b : B <~> Y) (f : X -> Y).
  Definition in_coordinates : A -> B := b^-1 o f o a.
  Definition in_coordinates_readback (x : A) :
    b (in_coordinates x) = f (a x) := eisretr b (f (a x)).
  Definition in_coordinates_fiber (u : B) (v : Y) (q : b u = v) :
    hfiber in_coordinates u <~> hfiber f v :=
    @equiv_functor_hfiber2 _ _ _ _ in_coordinates f a b
      (fun x => eisretr b (f (a x))) u v q.
  Local Definition cone_equivalence :
    Pushout (const_tt A) in_coordinates <~> Pushout (const_tt X) f :=
    equiv_pushout a (equiv_idmap Unit) b (fun _ => idpath) in_coordinates_readback.
  Definition in_coordinates_cofiber :
    [Pushout (const_tt A) in_coordinates, pushl tt] <~>* [Cofiber f, cf_apex f] :=
    Build_pEquiv' (pushout_sym oE cone_equivalence) idpath.
End Coordinates.

Definition quaternionic_small : Sphere@{Set} 7 -> Sphere@{Set} 4 :=
  in_coordinates (resize 7) (resize 4) Q.
Definition octonionic_small : Sphere@{Set} 15 -> Sphere@{Set} 8 :=
  in_coordinates (resize 15) (resize 8) O.

Definition quaternionic_readback := in_coordinates_readback (resize 7) (resize 4) Q.
Definition octonionic_readback := in_coordinates_readback (resize 15) (resize 8) O.
Definition quaternionic_cofiber := in_coordinates_cofiber (resize 7) (resize 4) Q.
Definition octonionic_cofiber := in_coordinates_cofiber (resize 15) (resize 8) O.

Local Definition projective_chart := QuaternionicProjectiveSpace.QuaternionicProjectiveSpace.hopf_fiber
  D (SphereUniverses.SphereUniverses.in_base_universe loops_coordinate).
Local Definition line_point : line marked = point (psphere 4) := 1.
Local Definition principal_chart : principal (line^-1 (line marked)) <~> Sphere 3 :=
  QuaternionicConsequences.QuaternionicConsequences.trivialize 1 marked idpath oE
  equiv_transport principal (eissect line marked).
Definition quaternionic_north : hfiber quaternionic_small (point (psphere@{Set} 4)) <~> Sphere@{Set} 3 :=
  resize 3 oE principal_chart oE projective_chart (line marked) oE
  in_coordinates_fiber (resize 7) (resize 4) Q _ _ (point_eq (resize 4) @ line_point^).
Definition octonionic_north : hfiber octonionic_small (point (psphere@{Set} 8)) <~> Sphere@{Set} 7 :=
  resize 7 oE QuaternionicConsequences.QuaternionicConsequences.octonionic_fiber oE
  in_coordinates_fiber (resize 15) (resize 8) O _ _ (point_eq (resize 8)).

Section ConnectedSphere.
  Context `{Univalence} {A : Type@{Set}} {B : pType@{Set}} {F : Type@{Set}} (p : A -> B)
    (c : IsConnected (Tr 0) B) (at_point : hfiber p (point B) <~> F).
  Definition spherical_from_chart (y : B) : merely (hfiber p y <~> F).
  Proof.
    pose proof (@merely_path_is0connected _ B c (point B) y) as w.
    strip_truncations. destruct w. exact (tr at_point).
  Defined.
End ConnectedSphere.

Definition quaternionic_spherical `{Univalence} := spherical_from_chart (B:=psphere@{Set} 4) quaternionic_small
  (@isconnected_pred_add 1 0 _ (isconnected_sn 2)) quaternionic_north.
Definition octonionic_spherical `{Univalence} := spherical_from_chart (B:=psphere@{Set} 8) octonionic_small
  (@isconnected_pred_add 5 0 _ (isconnected_sn 6)) octonionic_north.
