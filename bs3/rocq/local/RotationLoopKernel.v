From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Spaces.Finite Require Import Fin Finite.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import TorsorCoordinates TorsorInduction TorsorFundamentalGroup WindingPushout.
Require MarkedFrameOrders.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

Definition marked_regular_torsor_contractible `{Univalence} (G:Group):
  Contr {t:group_torsors G & t.1.1}.
Proof.
  set (Y:=fun t:group_torsors G=>t.1.1).
  refine (Build_Contr (sig Y) (trivial_torsor G;mon_unit) _). intros [t v].
  pose (i:=(torsor_orbit (G:=G) t v;fun g h=>torsor_product t g h v):labelled_isom G (regular_carrier G) t.1).
  pose (e:=torsor_path_isom G (trivial_torsor G) t).
  refine (path_sigma Y (trivial_torsor G;mon_unit) (t;v) (e^-1 i) _).
  refine (TorsorFundamentalGroup.carried G (e^-1 i) mon_unit @ _).
  exact (ap (fun h:labelled_isom G (regular_carrier G) t.1=>h.1 mon_unit) (eisretr e i) @ torsor_unit t v).
Defined.
Definition double_in_two_group {G:Group}(two:G<~>Bool)(x:G):x*x=mon_unit.
Proof.
  destruct (dec (two x=two mon_unit)) as [p|apart].
  - pose (h:=equiv_inj two p). rewrite h. apply grp_unit_l.
  - assert (neq:two(x*x)<>two x).
    { intro q. apply apart,ap. exact ((@grp_cancelL1 G x x)^-1 (equiv_inj two q)). }
    apply (equiv_inj two). destruct (two(x*x)),(two x),(two mon_unit);
      try reflexivity; try contradiction (apart idpath); contradiction (neq idpath).
Defined.
Module RotationLoopKernel.
Module S:=MarkedFrameOrders.MarkedFrameOrders.
Module W:=S.W.
Module R:=W.R.
Module O:=S.O.
Local Opaque R.rotation_group W.frames_at.
Section Regular.
Context `{Univalence}.
Local Definition pts (t:R.base):=t.1.1.
Local Definition rotations24:merely (R.rotation <~> Fin 24).
Proof.
  exact (Trunc_functor (-1) (fun e=>equiv_path _ _ (ap Fin R.rotation_order) oE e)
    (@merely_equiv_fin _ R.finite_rotations)).
Defined.
Local Definition pts24 (t:R.base):merely (pts t<~>Fin 24).
Proof. destruct t as [t p]. strip_truncations. destruct p. exact rotations24. Defined.
Local Definition full:={w:W.octahedral_frames & pts w.1}.
Local Definition size (a:full) : merely (Pi1 [full,a] <~> Fin 2) :=
  S.order pts 24 2 ltac:(repeat constructor) idpath pts24
    (@isconnected_contr (Tr 0) _ (marked_regular_torsor_contractible R.rotation_group)) a.
Context (t:W.frames_at R.origin).
Local Definition w:W.octahedral_frames:=(R.origin;t).
Local Definition a:full:=(w;@mon_unit R.rotation_group _).
Local Definition forget:full->W.octahedral_frames:=pr1.
Local Definition q:=O.q t.
Definition kernel_lifts (g:Pi1 [W.octahedral_frames,w])(h:q g=mon_unit):
  merely (hfiber (WindingPushout.group_action_on_paths forget a) g).
Proof.
  revert g h. simple refine (Trunc_ind _ _). intros p h.
  assert (eq:transport (fun v:W.octahedral_frames=>pts v.1) p a.2=a.2).
  { exact (transport_compose pts (@pr1 R.base W.frames_at) p a.2 @ h). }
  pose (l:=path_sigma (fun v:W.octahedral_frames=>pts v.1) a a p eq).
  apply tr. exists (tr l). exact (ap tr (@ap_pr1_path_sigma _ _ a a p eq)).
Defined.
Definition kernel_exponent_two (g:Pi1 [W.octahedral_frames,w])(h:q g=mon_unit):g*g=mon_unit.
Proof.
  pose proof (size a) as num. pose proof (kernel_lifts g h) as lift. strip_truncations.
  destruct lift as [v p]. destruct p.
  pose (f:=WindingPushout.group_action_on_paths forget a).
  refine ((grp_homo_op f v v)^ @ ap f (double_in_two_group (S.two^-1 oE num) v) @ grp_homo_unit f).
Defined.
End Regular.
End RotationLoopKernel.
