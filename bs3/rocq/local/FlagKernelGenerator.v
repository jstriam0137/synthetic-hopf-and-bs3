Require OctahedralAction.
From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import Z.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Spaces Require Import Int.
Require Import FixedRotationCoordinate CoverLoopFunctor CoverStabilizer WindingPushout CyclicFour MarkedCarrierUniverses.
Require OctahedralFrames RotationTorsors OrientedAxisLoops CyclicMarkedFrames SmallMarkedOrders TriangleRotationLifts.
Require Import RotationKernelAtFiber LocalFrameOrder.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module FlagKernelGenerator.
Module R:=RotationTorsors.RotationTorsors.
Module W:=OctahedralFrames.OctahedralFrames.
Module M:=W.M.
Module O:=OrientedAxisLoops.OrientedAxisLoops.
Local Notation pi_map:=WindingPushout.group_action_on_paths.
Section Flag.
Context `{Univalence} (t:flag_circle_frames R.origin).
Let w:W.octahedral_frames:=(R.origin;t).
Let i:=R.axes_at_origin^-1 OctahedralAction.OctahedralAction.z_axis.
Let d:=M.diagonals_at_origin^-1 M.main_diagonal.
Let b:flag_circle_space:=(w;(i,d)).
Let G:=Pi1 [W.octahedral_frames,w].
Let J:=Pi1 [flag_circle_space,b].
Let inc:GroupHomomorphism J G:=pi_map (@pr1 _ (fun v:W.octahedral_frames=>(R.axes v.1*M.diagonals v.1)%type)) b.
Let q:=O.q t.
Local Definition fixes_axis (g:J):R.act_axis (R.inverse (q (inc g))) OctahedralAction.OctahedralAction.z_axis=OctahedralAction.OctahedralAction.z_axis.
Proof.
 pose (j:=pi_map (M.flag_axis W.frames_at) b).
 pose (e:=pi_compose_on_classes (M.flag_axis W.frames_at) pr1 b g).
 pose (read:=eisretr R.axes_at_origin OctahedralAction.OctahedralAction.z_axis).
 pose (f:=@fixed_mark_action _ R.rotation_group OctahedralAction.OctahedralAction.axis _ R.act_axis W.frames_at t i (j g)).
 refine (ap (fun x=>R.act_axis (R.inverse (q x)) OctahedralAction.OctahedralAction.z_axis) e^ @ _).
 exact (ap (R.act_axis _) read^ @ f @ read).
Defined.
Local Definition fixes_diagonal (g:J):M.act (R.inverse (q (inc g))) M.main_diagonal=M.main_diagonal.
Proof.
 pose (j:=pi_map (M.flag_diagonal W.frames_at) b).
 pose (e:=pi_compose_on_classes (M.flag_diagonal W.frames_at) pr1 b g).
 pose (read:=eisretr M.diagonals_at_origin M.main_diagonal).
 pose (f:=@fixed_mark_action _ R.rotation_group M.diagonal _ M.act W.frames_at t d (j g)).
 refine (ap (fun x=>M.act (R.inverse (q x)) M.main_diagonal) e^ @ _).
 exact (ap (M.act _) read^ @ f @ read).
Defined.
Definition half_turn_lift : merely {s:G & prod (q s=TriangleRotationLifts.TriangleRotationLifts.edge) (s*s<>mon_unit)}.
Proof.
 pose proof (CyclicMarkedFrames.CyclicMarkedFrames.flagged_cyclic b) as gen. strip_truncations.
 destruct gen as [h onto]. pose (g:=h 1%int).
 assert (ne:inc g*inc g<>mon_unit).
 { intro zero. apply (square_nontrivial J h onto (SmallMarkedOrders.SmallMarkedOrders.flag_order b)).
   apply (cover_pi_injective (fun v:W.octahedral_frames=>(R.axes v.1*M.diagonals v.1)%type)
     (fun _=>_) w (i,d)).
   exact (grp_homo_op inc g g @ zero @ (grp_homo_unit inc)^). }
 destruct (TriangleRotationLifts.TriangleRotationLifts.flag_options (q (inc g))
    (fixes_axis g) (fixes_diagonal g)) as [unit|edge].
 - contradiction (ne (rotation_kernel_exponent R.rotation_group flag_circle_frames t (LocalFrameOrder.at_flag t) (inc g) unit)).
 - exact (tr (inc g;(edge,ne))).
Defined.
End Flag.
End FlagKernelGenerator.
