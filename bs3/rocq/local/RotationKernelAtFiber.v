From HoTT Require Import Basics Types HSet Truncations Pointed HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import TorsorCoordinates TorsorFundamentalGroup FiberLoopCount WindingPushout BinaryRotationKernel.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Section Fiber.
Context `{Univalence}(R:Group)(Y:group_torsors R->Type)(t:Y (trivial_torsor R)).
Local Notation B:=(group_torsors R).
Local Notation b:=(trivial_torsor R).
Local Notation w:=((b;t):sig Y).
Local Notation G:=(Pi1 [sig Y,w]).
Local Notation pr:=(@pr1 B Y).
Local Notation q:=(grp_homo_compose (torsor_pi_read R) (WindingPushout.group_action_on_paths pr w)).
Let setloops:=@istrunc_paths B 0 (torsors_one_type R) b b.
Let raw:=@Trunc_rec 0 (w=w) (b=b) setloops (@ap _ _ pr w w).
Let e: (b=b)<~>R:=equiv_groupisomorphism (torsor_pi_isom R) oE @equiv_tr 0 (b=b) setloops.
Local Definition agree (g:G):e (raw g)=q g.
Proof. revert g. simple refine (Trunc_ind _ _). intro p. reflexivity. Defined.
Definition rotation_kernel_fiber:hfiber q mon_unit <~> Pi1 [Y b,t].
Proof.
 refine (loop_fiber_at_unit Y b t setloops oE equiv_functor_sigma_id _). intro g.
 refine ((equiv_ap e (raw g) (idpath b))^-1%equiv oE _).
 exact (equiv_concat_lr (agree g) (grp_homo_unit (torsor_pi_read R))^).
Defined.
Context (two:merely(Pi1 [Y b,t]<~>Bool)).
Definition rotation_kernel_two:merely (hfiber q mon_unit<~>Bool):=
 Trunc_functor (-1) (fun f=>f oE rotation_kernel_fiber) two.
Definition rotation_kernel_only (x z:G)(kx:q x=mon_unit)(kz:q z=mon_unit)(ne:z<>mon_unit):
 merely ((x=mon_unit)+(x=z))%type.
Proof.
 refine (Trunc_functor (-1) _ rotation_kernel_two). intro i.
 pose (v:=(z;kz):hfiber q mon_unit). pose (u:=(mon_unit;grp_homo_unit q):hfiber q mon_unit).
 destruct (exhaust_two i v u (fun p=>ne(ap pr1 p)) (x;kx)) as [p|p].
 - right. exact (ap pr1 p).
 - left. exact (ap pr1 p).
Defined.
Definition rotation_kernel_exponent (x:G)(kx:q x=mon_unit):x*x=mon_unit.
Proof.
 pose proof rotation_kernel_two as i. strip_truncations.
 pose (u:=(mon_unit;grp_homo_unit q):hfiber q mon_unit). pose (v:=(x;kx):hfiber q mon_unit).
 destruct (dec (i v=i u)) as [p|apart].
 - assert (h:x=mon_unit) by exact (ap pr1 (equiv_inj i p)). rewrite h. exact (@grp_unit_l G mon_unit).
 - assert (ne:x<>mon_unit) by exact (fun h=>apart (ap i (path_sigma_hprop v u h))).
   assert (s:q (x*x)=mon_unit) by exact (grp_homo_op q x x @ ap011 (.*.) kx kx @ grp_unit_l mon_unit).
   destruct (exhaust_two i v u (fun h=>ne(ap pr1 h)) (x*x;s)) as [h|h].
   + contradiction (ne ((@grp_cancelL1 G x x)^-1 (ap pr1 h))).
   + exact (ap pr1 h).
Defined.
End Fiber.
