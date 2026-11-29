From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Colimits Require Import Pushout.
From HoTT.Homotopy Require Import Cofiber Join Suspension EMSpace.
From HoTT.Spaces Require Import Circle Spheres.
From HoTT.Spaces.Nat Require Import Core.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
From HoTT.Universes Require Import BAut.
Require QuaternionicProjectiveSpace OrientedCircleBU OrientedCircleEM SignedHopfLine.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module P := QuaternionicProjectiveSpace.QuaternionicProjectiveSpace.
Module U := OrientedCircleBU.OrientedCircleBU.
Module E := OrientedCircleEM.OrientedCircleEM.
Module H := SignedHopfLine.SignedHopfLine.

(** The join power has cardinal dimension (n + 1) times the width. *)
Fixpoint coordinate_width (width n : nat) : nat :=
  match n with
  | O => width
  | S k => (width + coordinate_width width k)%nat
  end.

Definition real_coordinate_width n : coordinate_width 1 n = S n.
Proof. induction n as [|n ih]; [reflexivity | exact (ap S ih)]. Defined.

Definition complex_coordinate_width n : coordinate_width 2 n = S (S (n*2)%nat).
Proof. induction n as [|n ih]; [reflexivity | exact (ap (fun k => S (S k)) ih)]. Defined.

Section Tower.
  Context (B : pType) (width : nat) (e : loops B <~> Sphere width.-1).

  Definition coordinates_sphere n :
    P.homogeneous_coordinates B n (point B) <~> Sphere (coordinate_width width n).-1.
  Proof.
    induction n as [|n ih].
    - exact e.
    - refine (equiv_join_sphere width (coordinate_width width n) oE _).
      exact (equiv_functor_join e ih oE equiv_join_sym' _ _).
  Defined.

  Definition total_sphere n : P.total B n <~> Sphere (coordinate_width width n).-1 :=
    coordinates_sphere n oE P.total_coordinates B n.

  Definition projective_line : P.HP B 1 <~> Susp (Sphere width.-1).
  Proof.
    refine (_ oE P.line_suspension B).
    exact (equiv_pushout e (equiv_idmap Unit) (equiv_idmap Unit) (fun _ => 1) (fun _ => 1)).
  Defined.

  Definition projection :
    Sphere (coordinate_width width 1).-1 -> Susp (Sphere width.-1) :=
    projective_line o (@pr1 (P.HP B 1) (P.principal B 1)) o (total_sphere 1)^-1.

  Definition projection_fiber (y : Susp (Sphere width.-1)) :
    hfiber projection y <~> P.principal B 1 (projective_line^-1 y).
  Proof.
    refine (P.projection_fiber B 1 (projective_line^-1 y) oE _). symmetry.
    refine (@equiv_functor_hfiber2 _ _ _ _ (@pr1 (P.HP B 1) (P.principal B 1)) projection
      (total_sphere 1) projective_line _ (projective_line^-1 y) y (eisretr projective_line y)).
    intro z. exact (ap (projective_line o (@pr1 (P.HP B 1) (P.principal B 1)))
      (eissect (total_sphere 1) z)^).
  Defined.

  Definition plane_cofiber : P.HP B 2 <~> Cofiber projection.
  Proof.
    refine (_ oE P.successor B 1).
    refine (equiv_pushout (total_sphere 1) projective_line (equiv_idmap Unit) _ (fun _=>1)).
    intro z. exact (ap (projective_line o (@pr1 (P.HP B 1) (P.principal B 1)))
      (eissect (total_sphere 1) z)^).
  Defined.

  Context {ua : Univalence} (connected : IsConnected (Tr 0) B).

  Definition merely_spherical n (x : P.HP B n) : merely (P.principal B n x <~> Sphere width.-1).
  Proof.
    pose proof (@merely_path_is0connected _ B connected (point B) x.1) as w.
    strip_truncations.
    exact (tr (e oE (P.orbit B n x w)^-1%equiv)).
  Defined.

  Definition projection_fiber_merely (y : Susp (Sphere width.-1)) :
    merely (hfiber projection y <~> Sphere width.-1) :=
    Trunc_functor (-1) (fun t => t oE projection_fiber y)
      (merely_spherical 1 (projective_line^-1 y)).
End Tower.

Section Lower.
  Context {ua : Univalence}.

  Definition BS0 := pBAut Bool.
  Definition BS1 := U.BU.
  Definition real_loops : loops BS0 <~> Sphere 0 :=
    equiv_S0_Bool^-1 oE equiv_bool_aut_bool^-1
      oE (path_baut (point BS0) (point BS0))^-1%equiv.
  Definition complex_loops : loops BS1 <~> Sphere 1 := U.circle_loops^-1*.
  Definition real_pointed_loops : loops BS0 <~>* psphere 0 :=
    Build_pEquiv' real_loops 1.

  Definition real_flip : loops BS0 := path_baut (point BS0) (point BS0) equiv_negb.
  Definition real_flip_transport (b : Bool) :
    transport (fun t : BS0 => t.1) real_flip b = negb b :=
    @transport_path_baut ua Bool (point BS0) (point BS0) equiv_negb b.

  Definition real_connected : IsConnected (Tr 0) BS0 := is0connected_component Bool.
  Definition complex_connected : IsConnected (Tr 0) BS1.
  Proof.
    apply (is0connected_merely_allpath BS1 (mA:=tr (point BS1))).
    intros x y. pose proof (U.merely_oriented_path x) as px.
    pose proof (U.merely_oriented_path y) as py.
    strip_truncations. exact (tr (px^ @ py)).
  Defined.

  Definition RP n := P.HP BS0 n.
  Definition CP n := P.HP BS1 n.
  Definition real_sphere_total n : P.total BS0 n <~> Sphere n :=
    equiv_path _ _ (ap (fun k : nat => Sphere k.-1) (real_coordinate_width n))
      oE total_sphere BS0 1 real_loops n.
  Definition complex_sphere_total n : P.total BS1 n <~> Sphere (S (n*2)%nat) :=
    equiv_path _ _ (ap (fun k : nat => Sphere k.-1) (complex_coordinate_width n))
      oE total_sphere BS1 2 complex_loops n.
  Definition real_line : RP 1 <~> Sphere 1 := projective_line BS0 1 real_loops.
  Definition complex_line : CP 1 <~> Sphere 2 := projective_line BS1 2 complex_loops.
  Definition real_projection : Sphere 1 -> Sphere 1 := projection BS0 1 real_loops.
  Definition complex_projection : Sphere 3 -> Sphere 2 := projection BS1 2 complex_loops.
  Definition real_projection_fiber := projection_fiber_merely BS0 1 real_loops real_connected.
  Definition complex_projection_fiber := projection_fiber_merely BS1 2 complex_loops complex_connected.
  Definition real_plane := plane_cofiber BS0 1 real_loops.
  Definition complex_plane := plane_cofiber BS1 2 complex_loops.
  Definition RP_infinity : P.infinity_pointed BS0 <~>* BS0 := P.infinity_pequiv BS0 real_connected.
  Definition CP_infinity : P.infinity_pointed BS1 <~>* BS1 := P.infinity_pequiv BS1 complex_connected.
  Definition CP_infinity_K2 : P.infinity_pointed BS1 <~>* K(abgroup_Z, 2) :=
    E.BU_to_integer_K2 o*E CP_infinity.

  Definition signed_line_universal (x : Sphere 2) :
    H.line x <~> (point BS1 = U.equatorial_classifier x) :=
    equiv_concat_l (point_eq U.oriented_classifying_equiv)^ _
      oE equiv_ap' U.oriented_classifying_equiv (tr North) (tr x)
      oE H.based_classified x.
End Lower.

