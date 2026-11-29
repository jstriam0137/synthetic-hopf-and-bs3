Require BinaryOctahedral.
Require OctahedralAction.
From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import WindingPushout TorsorFundamentalGroup ProjectivePlane.
Require GeometricAxialCharacter FrameDiagramCoordinates LowerOrbitTests PolarFrameRecognition.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Module AxialFrameCoordinates.
Module A:=GeometricAxialCharacter.GeometricAxialCharacter.
Module F:=FrameDiagramCoordinates.FrameDiagramCoordinates.
Module R:=F.R.
Module M:=F.M.
Local Notation coord:=LowerOrbitTests.LowerOrbitTests.group_coordinates.
Local Opaque R.rotation_group R.axes_at_origin M.diagonals_at_origin
  A.A.plane_map A.A.frame_family.
Section Diagram.
Context `{Univalence}.
Let Y:=A.A.frame_family.
Let I:=fun x:sig Y=>R.axes x.1.
Let D:=fun x:sig Y=>M.diagonals x.1.
Let J:={x:sig Y & (I x*D x)%type}.
Let U:=sig I.
Let V:=sig D.
Let u:J->U:=fun j=>(j.1;fst j.2).
Let v:J->V:=fun j=>(j.1;snd j.2).
Let r:Pushout u v->sig Y:=@Pushout_rec J U V u v (sig Y) pr1 pr1 (fun x=>idpath x.1).
Context (diagonal:V->real_projective_plane)
  (compatible:A.A.plane_map o u == diagonal o v).
Definition projection:=@Pushout_rec J U V u v _ A.A.plane_map diagonal compatible.
Context (t:Y R.origin).
Let w:=(R.origin;t):sig Y.
Let z:I w:=R.axes_at_origin^-1 OctahedralAction.OctahedralAction.z_axis.
Let d:D w:=M.diagonals_at_origin^-1 M.main_diagonal.
Let j:J:=(w;(z,d)).
Let q:=grp_homo_compose (torsor_pi_read R.rotation_group)
  (WindingPushout.group_action_on_paths (@pr1 R.base Y) w).
Definition coordinates (e:GroupIsomorphism BinaryOctahedral.BinaryOctahedral.group (Pi1[sig Y,w]))(over:forall g,q(e g)=R.quotient g):
  merely (coord u v j projection r).
Proof.
  refine (Trunc_functor (-1) _ (A.with_plane_chart t e over)). intros [ls square].
  exact (@F.chart H Y t e over real_projective_plane projection ls square).
Defined.

(** Recognition of the unmarked frame group supplies the last group
    coordinate. Both the choice of this coordinate and of a coordinate
    on the plane group are confined to propositional truncation. *)
Definition from_frames:merely (coord u v j projection r).
Proof.
  pose proof (PolarFrameRecognition.PolarFrameRecognition.recognized t) as recognized.
  strip_truncations. destruct recognized as [e over]. exact (coordinates e over).
Defined.
End Diagram.
End AxialFrameCoordinates.
