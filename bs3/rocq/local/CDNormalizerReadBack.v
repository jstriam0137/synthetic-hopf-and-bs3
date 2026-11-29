Require CDEulerHopfInput CDExteriorCancellation.
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Suspension Spaces.Spheres.
Require CDNormalizerExteriorReading CDNormalizerAxisMarks CDEulerExterior CDSignedNegativeExterior.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDNormalizerReadBack.
Local Notation C:=(Sphere@{Set} 1).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Section Read.
Context `{Univalence}.
Local Ltac read_with front source :=
  let tp:=type of source in
  lazymatch tp with concat_Ap ?h ?p = CDEulerExterior.CDEulerExterior.flagged ?cap0 ?cap1 ((?l @ ap _ ?angle) @ ?r^) =>
    let t:=type of (concat_Ap h p) in
    lazymatch t with ap ?f _ @ _ = _ @ ap ?g _ =>
      exact (front _ _ cap0 cap1 _ _ _ _ l r angle (CDExteriorCancellation.CDExteriorCancellation.cylinder h p) (ap (fun v=>sq_path v^) source)
        _ _ (ap_compose f CDEulerHopfInput.CDEulerHopfInput.read p) (ap_compose g CDEulerHopfInput.CDEulerHopfInput.read p)
        (CDExteriorCancellation.CDExteriorCancellation.cylinder (fun z=>ap CDEulerHopfInput.CDEulerHopfInput.read (h z)) p) (CDNormalizerExteriorReading.CDNormalizerExteriorReading.post_cylinder CDEulerHopfInput.CDEulerHopfInput.read h p))
    end end.
Definition before (a b:C)(q:Q):=ltac:(
  let h:=constr:(CDEulerExterior.CDEulerExterior.pre_meridian a b true false q) in read_with CDNormalizerExteriorReading.CDNormalizerExteriorReading.positive_cylinder h).
Definition after (a b:C)(q:Q):=ltac:(
  let chart:=constr:(CDSignedNegativeExterior.CDSignedNegativeExterior.normalized_post a b) in
  let h:=constr:(chart.2.2 true false q) in read_with CDNormalizerExteriorReading.CDNormalizerExteriorReading.negative_cylinder h).
End Read.
End CDNormalizerReadBack.
