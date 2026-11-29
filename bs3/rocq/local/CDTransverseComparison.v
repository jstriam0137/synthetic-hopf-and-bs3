Require CDBRLongitudeHemisphere.
From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Suspension.
From HoTT.Spaces Require Import Spheres.
Require CDThirdReflectionPole CDNormalizerGlobalPanel CDEulerUniformSpecialization CDCanonicalPanel.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDTransverseComparison.
Local Notation A0:=(Sphere@{Set} 0).

(** All third-type-polymorphic longitude fillers have a unique
    homotopy class when evaluated on the two signs. *)
Definition unique `{Univalence}
  (f g:forall A:Type@{Set},forall s:Susp A,CDCanonicalPanel.CDCanonicalPanel.square s):
  merely (f A0 = g A0).
Proof.
  pose (d:=fun (A:Type@{Set})(s:Susp A)=>CDThirdReflectionPole.CDThirdReflectionPole.D.relative (f A s) (g A s)).
  refine (Trunc_functor (-1) _ (CDThirdReflectionPole.CDThirdReflectionPole.uniform_null d)). intro h.
  apply path_forall. intro s. apply (equiv_inj (CDThirdReflectionPole.CDThirdReflectionPole.D.relative (f A0 s))).
  exact (CDThirdReflectionPole.CDThirdReflectionPole.F.chart_unit (f A0 s) @ (h s)^).
Defined.

(** The actual normalized BR transverse square and the Euler
    transverse square agree as families, up to propositional truncation. *)
Definition br_euler `{Univalence}:merely (CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.marked=CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_longitude).
Proof.
  pose (j:=unique (fun A=>(CDCanonicalPanel.CDCanonicalPanel.canonical A).1) CDEulerUniformSpecialization.CDEulerUniformSpecialization.diagonal).
  exact (Trunc_functor (-1) (fun p=>path_forall _ _ CDNormalizerGlobalPanel.CDNormalizerGlobalPanel.uniform @ p @
    path_forall _ _ CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_coordinate) j).
Defined.
End CDTransverseComparison.
