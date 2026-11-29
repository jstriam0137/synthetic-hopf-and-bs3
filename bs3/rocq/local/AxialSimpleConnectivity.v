From HoTT Require Import Basics Types HSet Pointed Truncations HFiber Colimits.Pushout.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Algebra.Groups Require Import Group.
Require Import ProjectivePlane UniversalAxis PolarAssembly OrbitSimpleConnectivity
  OrbitLoopQuotient WindingPushout PolarLoopLifting.
Require MarkedPoleCover OrientedAxisLoops.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Unset Universe Minimization ToSet.

Local Definition carry_null {A Z:Type}{f g:A->Z}(h:f==g){a:A}(p:a=a)(k:ap f p=1) : ap g p=1 :=
  fst (OrbitSimpleConnectivity.conjugate_identity (h a) (concat_Ap h p)) k.
Definition interchange_frame_mark {B:Type}(Y V:B->Type):
  {m:sig V & Y m.1} <~> {w:sig Y & V w.1}.
Proof. snapply equiv_adjointify.
 - intros [[t s] f]. exact ((t;f);s).
 - intros [[t f] s]. exact ((t;s);f).
 - intros [[t f] s]. reflexivity.
 - intros [[t s] f]. reflexivity.
Defined.
Module AxialSimpleConnectivity.
Module P := MarkedPoleCover.MarkedPoleCover.
Module O := OrientedAxisLoops.OrientedAxisLoops.
Module W := P.W.
Module R := P.R.
Module M := W.M.
Section Pushout.
Context `{Univalence} (ax:forall T:R.base, R.axes T -> polar_chart (W.sphere T) (W.reflection T))
  (ends:forall T i, R.signs T i <~> (ax T i).1.1.1).
Local Notation marked := (P.marked ax).
Local Definition axial := polar_frame_plane o marked.
Context (diagonal:W.diagonal_frames->real_projective_plane)
  (compatible:axial o M.flag_axis W.frames_at == diagonal o M.flag_diagonal W.frames_at).
Definition project : W.marked_overlap->real_projective_plane :=
  @Pushout_rec _ _ _ (M.flag_axis W.frames_at) (M.flag_diagonal W.frames_at) _ axial diagonal compatible.
Local Definition labels_connected : IsConnMap (Tr 0) (PolarSignDetection.polar_forget_signs o marked).
Proof.
  apply (sign_classifier_connected (P.labels ax)).
  refine (@isconnected_equiv' (Tr 0) _ _ (P.all_orientations ax ends)^-1%equiv _).
  refine (@isconnected_equiv' (Tr 0) _ _ (interchange_frame_mark W.frames_at R.vertices) _).
  refine (@isconnected_sigma (Tr 0) _ _ O.connected_marks _). intro m. exact (O.fiber_connected m.1).
  Unshelve. all: try exact H. all: exact _.
Defined.
Definition pushout_simply_connected : IsConnected (Tr 1) (Pushout project W.forget_marks).
Proof.
  pose proof (@center _ (@isconnected_pred (-1) _ (O.fiber_connected R.origin))) as t.
  strip_truncations. pose (mo:=O.m t). pose (axis0:=P.forget mo).
  pose (d:=@pushl _ _ _ (M.flag_axis W.frames_at) (M.flag_diagonal W.frames_at) axis0).
  refine (pushout_from_loop_relations d project W.forget_marks OrbitLoopQuotient.overlap_connected
     winding_plane_connected W.frames_connected _). intros Z hz g h b.
  pose (comparison:=fun y:P.oriented=>b (pushl (P.forget y))).
  pose (w:=mo.1). pose (on_paths:=WindingPushout.group_action_on_paths h w).
  assert (oriented_kill : forall p:mo=mo, on_paths (tr (ap pr1 p))=mon_unit).
  { intro p. change (@tr 0 _ (ap h (ap pr1 p))=tr 1). apply ap.
    refine ((ap_compose pr1 h p)^ @ _). apply (carry_null comparison p).
    refine (ap_compose (marked o P.forget) (g o polar_frame_plane) p @ _).
    exact (oriented_map_kills hz (marked o P.forget) (P.orient ax ends) (g o polar_frame_plane) mo p). }
  assert (right_kill : forall q:w=w, ap h q=1).
  { intro q. apply (equiv_inj (equiv_tr 0 (h w=h w))).
    exact (O.oriented_stabilizer_normally_generates t on_paths oriented_kill (tr q)). }
  split. 2: exact right_kill.
  pose (compare_axis:=fun x:W.coordinate_axis_frames=>(b (pushl x))^).
  assert (ax_kill : forall p:axis0=axis0, ap (g o polar_frame_plane) (ap marked p)=1).
  { intro p. refine ((ap_compose marked (g o polar_frame_plane) p)^ @ _).
    apply (carry_null compare_axis p). exact (ap_compose pr1 h p @ right_kill _). }
  intro q. pose (r:=(equiv_ap polar_frame_plane (marked axis0) (marked axis0))^-1 q).
  refine (ap (ap g) (eisretr (equiv_ap polar_frame_plane (marked axis0) (marked axis0)) q)^ @ _).
  refine ((ap_compose polar_frame_plane g r)^ @ _).
  exact (sign_surjective_kills hz marked labels_connected (g o polar_frame_plane) axis0 ax_kill r).
Defined.
End Pushout.
End AxialSimpleConnectivity.
