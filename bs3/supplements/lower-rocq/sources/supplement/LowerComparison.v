From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Homotopy Require Import Suspension.
From HoTT.Spaces Require Import Circle Spheres.
From Lower Require Import LowerProjective.
Require Lower.LineCounit.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module L := Lower.LineCounit.

Section Signed.
  Context {ua:Univalence}.

  Definition real_classifier : Sphere 1 -> BS0 :=
    @Susp_rec (Sphere 0) BS0 (point BS0) (point BS0) real_loops^-1.
  Definition real_classifier_meridian (x:Sphere 0) :
    ap real_classifier (merid x) = real_loops^-1 x :=
    @Susp_rec_beta_merid _ _ (point BS0) (point BS0) real_loops^-1 x.

  Definition real_north : ap real_classifier (merid North) = idpath :=
    real_classifier_meridian North @ eissect real_loops 1.
  Definition real_south : ap real_classifier (merid South) = real_flip :=
    real_classifier_meridian South.
  Definition real_stage_classifier (x:RP 1) :
    real_classifier (real_line x) = P.classifier BS0 1 x.
  Proof.
    refine (L.classify_line BS0 real_loops real_classifier 1 1 _ x).
    intro t. exact (concat_p1 _ @ real_classifier_meridian t @ (concat_1p _)^).
  Defined.

  Definition complex_stage_classifier (x:CP 1) :
    U.equatorial_classifier (complex_line x) = P.classifier BS1 1 x.
  Proof.
    refine (L.classify_line BS1 complex_loops U.equatorial_classifier 1 1 _ x).
    intro t. exact (concat_p1 _ @ U.classifier_meridian t @ (concat_1p _)^).
  Defined.

  Definition signed_stage_fiber (x:CP 1) :
    H.line (complex_line x) <~> P.principal BS1 1 x :=
    equiv_concat_r (complex_stage_classifier x) (point BS1)
      oE signed_line_universal (complex_line x).

  Definition signed_stage_total : P.total BS1 1 <~> psigma H.line :=
    equiv_functor_sigma' complex_line (fun x => (signed_stage_fiber x)^-1%equiv).

  Definition signed_hopf_map : Sphere 3 -> Sphere 2 :=
    @pr1 _ H.line o H.total^-1.

  Definition comparison_on_S3 : Sphere 3 <~> Sphere 3 :=
    H.total oE signed_stage_total oE (total_sphere BS1 2 complex_loops 1)^-1%equiv.

  Definition signed_projection_square (x:Sphere 3) :
    signed_hopf_map (comparison_on_S3 x) = complex_projection x.
  Proof.
    exact (ap (@pr1 _ H.line) (eissect H.total
      (signed_stage_total ((total_sphere BS1 2 complex_loops 1)^-1 x)))).
  Defined.

  Definition signed_sphere_fiber (y:Sphere 2) : hfiber complex_projection y <~> H.line y :=
    equiv_transport H.line (eisretr complex_line y)
      oE (signed_stage_fiber (complex_line^-1 y))^-1%equiv
      oE projection_fiber BS1 2 complex_loops y.
End Signed.

