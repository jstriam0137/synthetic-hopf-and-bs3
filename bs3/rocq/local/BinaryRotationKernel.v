From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
Require RotationLoopKernel.
Require Import WindingPushout.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Definition exhaust_two {X:Type}(e:X<~>Bool)(a b:X)(ne:a<>b)(x:X): (x=a)+(x=b).
Proof.
 assert (different:e a<>e b) by exact (fun q=>ne(equiv_inj e q)).
 assert (raw:(e x=e a)+(e x=e b)).
 { destruct (e x),(e a),(e b);try (left;reflexivity);try (right;reflexivity);contradiction (different idpath). }
 destruct raw as [p|p];[left|right];exact (equiv_inj e p).
Defined.
Module BinaryRotationKernel.
Module K:=RotationLoopKernel.RotationLoopKernel.
Module W:=K.W.
Module R:=K.R.
Local Opaque R.rotation_group W.frames_at.
Section Kernel.
Context `{Univalence} (t:W.frames_at R.origin).
Local Notation group:=(Pi1 [W.octahedral_frames,K.w t]).
Local Notation q:=(K.O.q t).
Definition only_two (g k:group)(same:q g=mon_unit)(central:q k=mon_unit)(ne:k<>mon_unit):
 merely ((g=mon_unit)+(g=k))%type.
Proof.
 pose proof (K.size (K.a t)) as two. pose proof (K.kernel_lifts t g same) as a.
 pose proof (K.kernel_lifts t k central) as b. strip_truncations.
 destruct a as [x ex],b as [y ey]. pose (f:=WindingPushout.group_action_on_paths K.forget (K.a t)).
 assert (n:y<>mon_unit). { intro p. apply ne. exact (ey^ @ ap f p @ grp_homo_unit f). }
 destruct (exhaust_two (K.S.two^-1 oE two) y mon_unit n x) as [e|e].
 - apply tr,inr. exact (ex^ @ ap f e @ ey).
 - apply tr,inl. exact (ex^ @ ap f e @ grp_homo_unit f).
Defined.
End Kernel.
End BinaryRotationKernel.
