From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import HSpace Cofiber.
From HoTT.Spaces Require Import Spheres.
From HoTT.Axioms Require Import Univalence.
Require DeloopedCoherence HigherRebracketing BracketingCoherence AssociahedronFive SphereUniverses.
Require QuaternionicProjectiveSpace ClutchingIntoProjectivePlane OctonionicHopf CayleyPlane.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Module QuaternionicGeometry.
Module C := DeloopedCoherence.DeloopedCoherence.
Module R := HigherRebracketing.HigherRebracketing.
Module Q := QuaternionicProjectiveSpace.QuaternionicProjectiveSpace.
Module K := BracketingCoherence.BracketingCoherence.
Module L := ClutchingIntoProjectivePlane.ClutchingIntoProjectivePlane.
Module O := OctonionicHopf.OctonionicHopf.
Module P := CayleyPlane.CayleyPlane.

(** Abstracting the base here lets Rocq check the bundle comparisons
    without unfolding the octahedral construction during instance search. *)
Section Delooping.
Polymorphic Universe base_level.
Polymorphic Constraint Set < base_level.
Context (base:pType@{base_level}) (deloop:loops base <~>* psphere@{Set} 3)
  (connected:IsConnected (Tr 0) base).

Local Definition quaternion_coordinates := SphereUniverses.SphereUniverses.in_base_universe deloop.
Local Definition e : psphere 3 <~>* loops base := quaternion_coordinates^-1*.
Definition multiply := C.multiply e.
Definition laws : C.Laws (psphere 3) multiply := C.pull_laws e.
Definition associator := C.associator laws.
Definition pentagonator := C.pentagonator laws.
Definition triangulator := C.triangulator laws.
Definition associahedron_five := AssociahedronFive.AssociahedronFive.loop_associahedron e.
Definition higher {n:nat} := @C.higher base (psphere 3) e n.
Definition normalized_fillers {n:nat} :=
  @R.normalized_fillers _ base n (point base).

Definition rebracketing (inputs:nat->psphere 3) {i j} {a b:K.tree i j} (d f:K.route a b) :=
  K.loop_composites e inputs d f.
Definition higher_rebracketing {i j} (a b:K.tree i j) :=
  K.higher_fill (point base) a b.

Definition HP := Q.HP_pointed base.
Definition inclusion := Q.pointed_inclusion base.
Definition tautological := Q.principal base.
Definition free_transitive := Q.free_transitive base.
Definition sphere_total := Q.sphere_total base quaternion_coordinates.
Definition trivialize := Q.trivialize base quaternion_coordinates.
Definition sphere_fibers := Q.merely_spherical base quaternion_coordinates connected.
Definition successor := Q.successor base.
Definition HP0 := Q.zero base.
Definition HP1 := Q.line base quaternion_coordinates.
Definition quaternionic_hopf := Q.hopf base quaternion_coordinates.
Definition HP2 := Q.plane base quaternion_coordinates.
Definition HP_infinity := Q.infinity_pointed base.
Definition HP_infinity_equiv : HP_infinity <~>* base :=
  Q.infinity_pequiv base connected.

(** The line carries the Hopf family for [multiply]. Its extension over
    the plane supplies the associator used in Cayley–Dickson doubling. *)
Local Instance quaternionic_hspace : IsHSpace (psphere 3) := C.hspace e.
Definition attaching_cofiber_equiv :=
  @L.map_to_plane univalence_axiom (psphere 3) base quaternionic_hspace _ e (C.preserves e).
Definition bundle_extends :=
  @L.extends univalence_axiom (psphere 3) base quaternionic_hspace _ e (C.preserves e).
Definition plane_associator : Associative multiply :=
  @L.associator univalence_axiom (psphere 3) base quaternionic_hspace _ e (C.preserves e).

(** Doubling can also be applied directly to the loop-induced associator. *)
Definition hopf_from_loop_associator : psphere 15 ->* psphere 8 :=
  O.projection e quaternionic_hspace (C.preserves e) associator.
Definition fiber_from_loop_associator : pfiber hopf_from_loop_associator <~>* psphere 7 :=
  O.fiber e quaternionic_hspace (C.preserves e) associator.

Definition octonionic_family : pFam (psphere 8) :=
  O.family e quaternionic_hspace (C.preserves e) plane_associator.
Definition octonionic_total : psigma octonionic_family <~>* psphere 15 :=
  O.total e quaternionic_hspace (C.preserves e) plane_associator.
Definition octonionic_projection : psphere 15 ->* psphere 8 :=
  O.projection e quaternionic_hspace (C.preserves e) plane_associator.
Definition octonionic_fiber : pfiber octonionic_projection <~>* psphere 7 :=
  O.fiber e quaternionic_hspace (C.preserves e) plane_associator.
Definition octonionic_fibers (y:psphere 8) :
  merely (hfiber octonionic_projection y <~> Sphere 7).
Proof.
  pose (c:=@isconnected_pred_add 5 0 (psphere 8) (isconnected_sn 6)).
  pose proof (@merely_path_is0connected _ (psphere 8) c (point (psphere 8)) y) as p.
  strip_truncations. destruct p. exact (tr (octonionic_fiber : _ <~> _)).
Defined.

Definition octonionic_inclusion : psphere 7 ->* psphere 15 :=
  O.inclusion e quaternionic_hspace (C.preserves e) plane_associator.

Definition cayley_plane := P.plane octonionic_projection.
Definition cayley_line : psphere 8 ->* cayley_plane := P.line octonionic_projection.
Definition cayley_quotient :
  [Cofiber cayley_line, cf_apex cayley_line] <~>* psphere 16 :=
  P.quotient_by_line octonionic_projection.
End Delooping.
End QuaternionicGeometry.
