Require OctahedralAction.
From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
From HoTT.Spaces Require Import Int.
Require Import CoverStabilizer CoverLoopFunctor RotationCoverAction WindingPushout CyclicEight FixedRotationCoordinate MarkedCarrierUniverses.
Require CyclicMarkedFrames PoleRotationPowers ReverseAxialRotation MarkedPoleCover OrientedAxisLoops OctahedralFrames RotationTorsors SmallMarkedOrders.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module SignedAxisKernel.
Module O:=OrientedAxisLoops.OrientedAxisLoops.
Module W:=OctahedralFrames.OctahedralFrames.
Module R:=RotationTorsors.RotationTorsors.
Module P:=MarkedPoleCover.MarkedPoleCover.
Module T:=ReverseAxialRotation.ReverseAxialRotation.
Module F:=PoleRotationPowers.PoleRotationPowers.
Local Notation pi_map:=WindingPushout.group_action_on_paths.
Local Definition pow4 {G:Group}(g:G):=(g*g)*(g*g).
Local Definition map_four {G K:Group}(f:GroupHomomorphism G K)(c:G):
 f (pow4 c)=pow4 (f c).
Proof. unfold pow4. rewrite !grp_homo_op. reflexivity. Defined.
Section Geometry.
Context `{Univalence} (t:signed_circle_frames R.origin).
Local Definition m:signed_circle_space:=((R.origin;t);O.chosen).
Local Definition w:=m.1.
Local Definition group:=Pi1 [signed_circle_space,m].
Local Definition G:=Pi1 [W.octahedral_frames,w].
Local Definition a:=P.forget m.
Local Definition axis_group:=Pi1 [W.coordinate_axis_frames,a].
Local Definition incl:GroupHomomorphism group G:=pi_map (@pr1 _ (fun y:W.octahedral_frames=>R.vertices y.1)) m.
Local Definition j:GroupHomomorphism group axis_group:=pi_map P.forget m.
Local Definition axis_incl:GroupHomomorphism axis_group G:=pi_map (@pr1 _ (fun y:W.octahedral_frames=>R.axes y.1)) a.
Definition triangle (x:group):axis_incl (j x)=incl x:=pi_compose_on_classes P.forget pr1 m x.
Local Definition proj:GroupHomomorphism group R.rotation_group:=grp_homo_compose (O.q t) incl.
Local Definition i_injective (x y:group):incl x=incl y->x=y:=
  cover_pi_injective (fun v:W.octahedral_frames=>R.vertices v.1) (fun _=>_) w O.chosen x y.
Local Definition fixed_inverse (g:group):R.act (R.inverse (proj g)) T.z=T.z.
Proof.
 pose (read:=eisretr R.vertices_at_origin T.z).
 refine (ap (R.act (R.inverse (proj g))) read^ @ _ @ read).
 exact (@fixed_mark_action _ R.rotation_group OctahedralAction.OctahedralAction.vertex _ R.act W.frames_at t O.chosen g).
Defined.
Definition kernel_generator : merely
 {c:group & (incl (pow4 c)<>mon_unit) *
   ((O.q t (incl (pow4 c))=mon_unit)*(R.act (proj c) T.z=T.z))}%type.
Proof.
 pose proof (CyclicMarkedFrames.CyclicMarkedFrames.signed_cyclic m) as gen. strip_truncations. destruct gen as [h onto].
 pose (c:=h 1%int). destruct (F.fixes_and_fourth (proj c) (fixed_inverse c)) as [fixes four].
 apply tr. exists c. split.
 - intro p. apply (fourth_nontrivial group h onto (SmallMarkedOrders.SmallMarkedOrders.pole_order m)).
   apply i_injective. exact (p @ (grp_homo_unit incl)^).
 - split. 2: exact fixes. exact (map_four proj c @ four).
Defined.
End Geometry.
End SignedAxisKernel.
