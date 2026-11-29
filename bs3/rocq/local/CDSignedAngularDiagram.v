Require CDEulerUniformSpecialization CDLongitudeDiagram CDNormalizerProjectedDiamond.
From HoTT Require Import Basics Types Pointed Truncations Cubical.PathSquare Homotopy.Join.Core Homotopy.Suspension Spaces.Spheres.
From Octonionic Require Import BRDiagrams BRDiagramReversal JoinRec2Naturality.
Require CDSignedJoinInput CDWeightedComparison CDEulerHopfInput.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDSignedAngularDiagram.
Local Notation C:=(Sphere@{Set} 1).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation J:=(Join@{Set Set Set} C C).
Local Notation north:=(@North C).
Local Notation south:=(@South C).
Section Diagram.
Context `{Univalence}.
Let slot (c d:C):Q:=CDEulerHopfInput.CDEulerHopfInput.longitude (CDEulerHopfInput.CDEulerHopfInput.ratio c d).
Context (up:forall a b:C,north=south)(down:forall a b:C,south=north)
  (left:forall (a:C)(q:Q),north=south)(right:forall (b:C)(q:Q),south=north)
  (native:forall a b q,left a q @ down a b=up a b @ right b q).
Definition raw:Join2Data C C C C (Susp C):=
  Build_Join2Data (fun _ _=>North) (fun _ _=>South) (fun _ _=>South) (fun _ _=>North)
    (fun a c d=>left a (slot c d)) (fun b c d=>right b (slot c d))
    (fun _ a b=>up a b) (fun _ a b=>down a b)
    (fun a b c d=>native a b (slot c d)).
Context (t b:C->C->C)(l r:C->Q->C)
  (mt:forall a z,up a z=merid (t a z))
  (mb:forall a z,down a z=(merid (b a z))^)
  (ml:forall a q,left a q=merid (l a q))
  (mr:forall z q,right z q=(merid (r z q))^).
Definition angles:CDLongitudeDiagram.CDLongitudeDiagram.labels.
Proof.
  intros [[| | |] [a [c d]]].
  - exact (t a c).
  - exact (b a c).
  - exact (l a (slot c d)).
  - exact (r a (slot c d)).
Defined.
Definition marked (a z:C)(q:Q):CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.square_at ((t a z,b a z),(l a q,r z q)) :=
  sq_GGGG (mt a z) (mb a z) (ml a q) (mr z q) (sq_path (native a z q)^).
Definition diagram:CDLongitudeDiagram.CDLongitudeDiagram.diagram:=(angles;fun a b c d=>marked a b (slot c d)).
Definition raw_marked:raw=CDLongitudeDiagram.CDLongitudeDiagram.data diagram.
Proof.
  srapply rebase_join2_data.
  - intros a c d. exact (ml a (slot c d)).
  - intros z c d. exact (mr z (slot c d)).
  - intros c a z. exact (mt a z).
  - intros d a z. exact (mb a z).
  - intros a z c d. exact (CDSignedJoinInput.CDSignedJoinInput.marked_interchange (mt a z) (mb a z) (ml a (slot c d))
      (mr z (slot c d)) (native a z (slot c d))).
Defined.
Definition framed (a z:C)(q:Q):CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.framed:=(((t a z,b a z),(l a q,r z q));marked a z q).
Definition weighted_condition:=forall a z c d:C,framed a z (slot c d)=CDWeightedComparison.CDWeightedComparison.weighted CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_longitude a z c d.
Definition weighted (h:weighted_condition):raw=CDLongitudeDiagram.CDLongitudeDiagram.data CDWeightedComparison.CDWeightedComparison.euler_diagram :=
  raw_marked @ ap CDLongitudeDiagram.CDLongitudeDiagram.data (CDLongitudeDiagram.CDLongitudeDiagram.equal diagram CDWeightedComparison.CDWeightedComparison.euler_diagram
    (fun a z c d=>h a z c d @ (CDWeightedComparison.CDWeightedComparison.euler_frame a z c d)^)).
End Diagram.
End CDSignedAngularDiagram.
