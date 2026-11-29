From HoTT Require Import Basics Types Pointed Truncations Cubical.PathSquare
  Homotopy.Join.Core Homotopy.Suspension Homotopy.HSpace Homotopy.HSpaceS1 Spaces.Spheres.
From Octonionic Require Import BRDiamond BRDiamondNaturality BRDiamondComposition
  BRImaginaryDiamond BRImaginaryActions BRMiddleDiamond BRDiagrams BRPinnedDiagram JoinRec2Naturality.
Require CDTransverseComparison CDLongitudeDiagram CDBRLongitudeHemisphere
  CDNormalizerProjectedDiamond CDEulerUniformSpecialization HopfStage.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDWeightedComparison.
Local Notation C:=(psphere@{Set} 1).
Local Notation m:=sgop_s1.
Local Notation bar:=HopfStage.complex_conj.
Definition reframe {a b c d a' b' c' d':C}(p:a=a')(q:b=b')(r:c=c')(s:d=d')
  (v:CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.square_at ((a,b),(c,d))):
  (((a,b),(c,d));v)=(((a',b'),(c',d'));sq_GGGG (ap merid p) (ap (fun x:C=>(merid x)^) q)
      (ap merid r) (ap (fun x:C=>(merid x)^) s) v) :>CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.framed.
Proof. destruct p,q,r,s. reflexivity. Defined.
Section Actual.
Context `{Univalence}.
Let ratio:=CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.F.P.angle C C m (fun u=>isequiv_hspace_right_op u).
Definition pole (s:C):CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.angles:=((North,South),(s,susp_neg (Sphere 0) s)).

(** The two readers use the same longitude on each join edge. The
    fiber of the pushout universal property also identifies the cell
    they return and retains the four edge computations. *)
Local Definition unmarked (s:C):
  (CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.read_square CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.angle (packed_phase s)).2=CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.picture (br_diamond (Sphere 0) s).
Proof.
  pose (d:=br_diamond (Sphere 0) s).
  pose (w:=(CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.prescribed CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.angle).2).
  refine ((BRDiamondComposition.action_on_edges South s North s d
    (CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.draw CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.angle) w (fun u=>CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.edge CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.angle (fst u) (snd u)))^ @ _).
  pose (beta:=fun (x y:C)=>ltac:(
    let z:=constr:((sq_path (idpath (jglue x y @ (jglue x y)^))):Diamond x x y y) in
    let pic:=eval cbv beta zeta delta [CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.picture] in (CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.picture z) in
    lazymatch pic with map_oriented_square ?f ?e _ _ _ _=> exact e end)).
  let pic:=eval cbv beta zeta delta [CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.picture] in (CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.picture d) in
  lazymatch pic with map_oriented_square ?f _ _ _ _ _ =>
    refine (_ @ BRDiamondComposition.action_on_edges South s North s d f w
      (fun u=>beta (fst u) (snd u))) end.
  apply CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.same_reading.
Defined.
Definition marked (s:C):
  CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.read_square CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.angle (packed_phase s)=(pole s;CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.marked s).
Proof.
  refine (ap (fun v=>((CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.read_square CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.angle (packed_phase s)).1;v):CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.framed) (unmarked s) @ _).
  exact (reframe (CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.upper North) (CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.diagonal_mark s) (CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.upper s) (CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.lower_mark s)
    (CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.picture (br_diamond (Sphere 0) s))).
Defined.
Definition phase (a b c d:C):=m (bar (CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.F.inner a b)) (ratio c d).
Definition weight (a b:C):=m (bar (CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.F.outer a b)).
Definition weighted (s:forall t:C,CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.square_at (pole t))(a b c d:C):CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.framed:=
  CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.send (weight a b) (pole (phase a b c d);s (phase a b c d)).
Definition cd_frame (a b c d:C):CDLongitudeDiagram.CDLongitudeDiagram.frame CDLongitudeDiagram.CDLongitudeDiagram.cayley_dickson a b c d=weighted CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.marked a b c d :=
  CDLongitudeDiagram.CDLongitudeDiagram.factor a b c d @ ap (CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.send (weight a b)) (marked (phase a b c d)).
Local Definition move (a b c d:C):= (cd_frame a b c d)..1.
Let output:=weighted CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_longitude.

(** The attaching paths supply a global choice of coordinates with
    each edge depending on its three slots. Only the square filler
    changes in these coordinates. *)
Definition euler_diagram:CDLongitudeDiagram.CDLongitudeDiagram.diagram:=(CDLongitudeDiagram.CDLongitudeDiagram.cayley_dickson.1;
  fun a b c d=>transport CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.square_at (move a b c d)^ (output a b c d).2).
Definition euler_frame (a b c d:C):CDLongitudeDiagram.CDLongitudeDiagram.frame euler_diagram a b c d=output a b c d.
Proof.
  apply (path_sigma' _ (move a b c d)). apply transport_pV.
Defined.
Local Opaque CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.marked CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_longitude weight phase CDLongitudeDiagram.CDLongitudeDiagram.cayley_dickson euler_diagram.
Local Definition change_filler
  (h:CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.marked=CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_longitude)(a b c d:C):weighted CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.marked a b c d=output a b c d :=
  ap (fun z:forall t:C,CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.square_at (pole t)=>weighted z a b c d) h.
Definition diagrams:merely (CDLongitudeDiagram.CDLongitudeDiagram.cayley_dickson=euler_diagram).
Proof.
  refine (Trunc_functor (-1) _ CDTransverseComparison.CDTransverseComparison.br_euler). intro h.
  apply CDLongitudeDiagram.CDLongitudeDiagram.equal. intros a b c d.
  exact (cd_frame a b c d @ change_filler h a b c d @ (euler_frame a b c d)^).
Defined.
Definition evaluation:merely (forall a x,
  evaluate_join2 (CDLongitudeDiagram.CDLongitudeDiagram.data euler_diagram) a x =
  CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.draw ratio (@hspace_op (pjoin C C) HopfStage.join_circle_hspace a x)).
Proof.
  refine (Trunc_functor (-1) _ diagrams). intros h a x.
  exact (ap (fun w=>evaluate_join2 (CDLongitudeDiagram.CDLongitudeDiagram.data w) a x) h^ @ CDLongitudeDiagram.CDLongitudeDiagram.computes a x).
Defined.
End Actual.
End CDWeightedComparison.
