From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import HSpace HSpaceS1 Hopf Suspension.
From HoTT.Spaces Require Import Circle Int Spheres.
Require HopfStage ProjectivePlane WindingClutch.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** The circle constructor [loop] gives the positive orientation. On the
    suspension circle this is [merid North @ (merid South)^]. A transition
    sends a north-chart vector to its south-chart coordinates. *)
Module SignedHopfLine.
Section Construction.
  Context `{Univalence}.

  Definition line : pFam (psphere 2) := ProjectivePlane.complex_hopf.
  Definition total : psigma line <~>* psphere 3 :=
    ProjectivePlane.complex_total_sphere.

  Definition forward (x : Sphere 1) : Sphere 1 -> Sphere 1 :=
    transport line (merid x).
  Definition backward (x : Sphere 1) : Sphere 1 -> Sphere 1 :=
    transport line (merid x)^.

  Definition rotation (x : Sphere 1) : forward x == sgop_s1 x :=
    transport_hopf_construction x.

  Definition forward_value (x : Sphere 1) := forward x North.
  Definition forward_identity (x : Sphere 1) : forward_value x = x :=
    rotation x North @ rightidentity_s1 x.

  Definition backward_value (x : Sphere 1) := backward x North.
  Definition backward_conjugate (x : Sphere 1) :
    backward_value x = HopfStage.complex_conj x.
  Proof.
    apply (equiv_inj (equiv_transport line (merid x))).
    refine (transport_pV line (merid x) North @ _).
    symmetry. refine (rotation x _ @ _).
    exact (commutative_sgop_s1 x _ @ HopfStage.complex_left_inverse x).
  Defined.

  (** The actual polar trivializations determine full inverse transition
      maps; this computes them on every vector. *)
  Definition backward_rotation (x y : Sphere 1) :
    backward x y = sgop_s1 (HopfStage.complex_conj x) y.
  Proof.
    apply (equiv_inj (equiv_transport line (merid x))).
    refine (transport_pV line (merid x) y @ _). symmetry.
    refine (rotation x _ @ _).
    refine (associative_sgop_s1 x _ y @ _).
    refine (ap (fun u => sgop_s1 u y)
      (commutative_sgop_s1 x _ @ HopfStage.complex_left_inverse x) @ _).
    apply leftidentity_s1.
  Defined.

  Local Definition observed {X Y : Type} (f : X -> Y) {a : X} {b : Y}
      (at_base : f a = b) (p : a = a) : b = b :=
    at_base^ @ ap f p @ at_base.
  Local Definition observed_homotopy {X Y : Type} {f g : X -> Y}
      (h : f == g) {a a' : X} (p : a = a') :
      (h a)^ @ ap f p @ h a' = ap g p.
  Proof. destruct p. exact (whiskerR (concat_p1 _) _ @ concat_Vp _). Defined.

  Definition generator : @North (Sphere 0) = North := HopfStage.circle_generator.
  Definition circle_coordinate : ap S1_to_Circle generator = loop.
  Proof.
    unfold generator, HopfStage.circle_generator, S1_to_Circle.
    rewrite ap_pp, ap_V, !Susp_rec_beta_merid. apply concat_p1.
  Defined.

  Definition forward_loop :=
    observed forward_value (forward_identity North) generator.
  Definition backward_loop :=
    observed backward_value (backward_conjugate North) generator.
  Definition forward_generator : forward_loop = generator :=
    observed_homotopy forward_identity generator @ ap_idmap generator.
  Definition backward_generator : backward_loop = generator^ :=
    observed_homotopy backward_conjugate generator @ HopfStage.conjugate_generator.

  Definition winding (p : @North (Sphere 0) = North) : Int :=
    Circle_encode base (ap S1_to_Circle p).

  Definition north_to_south_degree : winding forward_loop = 1%int.
  Proof.
    unfold winding. rewrite forward_generator, circle_coordinate.
    exact (transport_Circle_code_loop zero).
  Defined.
  Definition south_to_north_degree : winding backward_loop = (-1)%int.
  Proof.
    unfold winding. rewrite backward_generator, ap_V, circle_coordinate.
    exact (transport_Circle_code_loopV zero).
  Defined.

  (** The exact path classifier provided by the BS3 manuscript. *)
  Definition K := Tr 2 (Sphere 2).
  Definition classifying_map (z : Sphere 2) : K := tr z.
  Definition classified (z : Sphere 2) :
    line z <~> (classifying_map North = classifying_map z) :=
    WindingClutch.hopf_classifies_paths z.

  Definition equator (x : Sphere 1) :=
    ap classifying_map (merid x) @ (ap classifying_map (merid North))^.
  Definition oriented_equator : Sphere 1 <~> (classifying_map North = classifying_map North) :=
    WindingClutch.equator_coordinates.
  Definition oriented_equator_value (x : Sphere 1) : oriented_equator x = equator x := 1.
  Definition classified_meridian (x : Sphere 1) :
    transport (fun z => classifying_map North = classifying_map z) (merid x) 1
      @ (ap classifying_map (merid North))^ = oriented_equator x.
  Proof.
    rewrite transport_paths_Fr, concat_1p. reflexivity.
  Defined.

  (** Normalize the manuscript's family equivalence at the actual unit.
      Both chart functions of this equivalence then compute to the very
      same oriented equatorial map. *)
  Definition based_classified (z : Sphere 2) :
    line z <~> (classifying_map North = classifying_map z) :=
    equiv_concat_l ((classified North North)^) _ oE classified z.
  Definition classified_unit : based_classified North North = 1 := concat_Vp _.

  Local Definition chart_naturality {s t : Sphere 2} (p : s = t) (v : line s) :
    based_classified t (transport line p v) = based_classified s v @ ap classifying_map p.
  Proof. destruct p. exact (concat_p1 _)^. Defined.

  Definition southern_chart :
    line South <~> (classifying_map North = classifying_map North) :=
    equiv_concat_r ((ap classifying_map (merid North))^) _ oE based_classified South.
  Local Definition meridian_chart (x v : Sphere 1) :
    southern_chart (forward x v) =
    (based_classified North v @ ap classifying_map (merid x))
      @ (ap classifying_map (merid North))^ :=
    whiskerR (chart_naturality (merid x) v) _.

  Definition southern_chart_orientation (x : Sphere 1) : southern_chart x = oriented_equator x.
  Proof.
    refine ((ap southern_chart (forward_identity x))^ @ meridian_chart x North @ _).
    rewrite classified_unit, concat_1p. reflexivity.
  Defined.
  Definition northern_chart_orientation (v : Sphere 1) :
    based_classified North v = oriented_equator v.
  Proof.
    refine (_ @ southern_chart_orientation v). symmetry.
    refine ((ap southern_chart (rotation North v @ leftidentity_s1 v))^
      @ meridian_chart North v @ _).
    apply concat_pp_V.
  Defined.
End Construction.
End SignedHopfLine.
