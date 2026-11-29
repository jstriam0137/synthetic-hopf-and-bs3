From HoTT Require Import Basics Types HSet Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
Require Import CentralDoubleCover.
Require BinaryOctahedral RotationTorsors TriangleRewriting TriangleRotationLifts BinaryTriangleDetection.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module BinaryCoverRecognition.
Module R:=RotationTorsors.RotationTorsors.
Module T:=TriangleRotationLifts.TriangleRotationLifts.
Module D:=BinaryTriangleDetection.BinaryTriangleDetection.
Section Recognition.
Context `{Funext} {G:Group}(q:GroupHomomorphism G R.rotation_group)
 (onto:forall r,merely (hfiber q r))(z:G)(zker:q z=mon_unit)(ne:z<>mon_unit)(zz:z*z=mon_unit)
 (kernel:forall k,q k=mon_unit -> merely ((k=mon_unit)+(k=z))%type)
 (a b:G)(qa:q a=T.quarter)(qb:q b=T.edge)(a4:(a*a)*(a*a)=z)(b2:b*b=z).
Definition recognition:merely {i:GroupIsomorphism BinaryOctahedral.BinaryOctahedral.group G & forall s,q (i s)=R.quotient s}.
Proof.
 pose proof (onto T.third) as uc. pose proof (onto T.conjugator) as us. strip_truncations.
 destruct uc as [x cx],us as [s qs].
 pose proof (cube_lift q z zker ne zz kernel x (ap (fun t:R.rotation=>R.compose (R.compose t t) t) cx @ T.third_order)) as eh.
 strip_truncations. destruct eh as [c [qc c3]]. pose (qc':=qc @ cx).
 pose (comm:=central_commutes q z zker ne kernel).
 pose (v:=grp_conj s b).
 assert (same:q v=q (a*c)).
 { refine (grp_homo_conj q s b @ _ @ (grp_homo_op q a c)^).
   exact (ap011 (fun u v:R.rotation_group=>grp_conj u v) qs qb @ T.conjugate_edge @ (ap011 R.compose qa qc')^). }
 assert (ac2:(a*c)*(a*c)=z).
 { refine ((square_independent q z zker ne zz kernel v (a*c) same)^ @ _).
   refine ((grp_homo_op (grp_conj s) b b)^ @ ap (grp_conj s) b2 @ _).
   exact (ap (fun t=>t*inv s) (comm s) @ grp_inv_gg_V z s). }
 pose (h:=TriangleRewriting.binary_triangle_hom a c z a4 c3 ac2 zz (comm a)^ (comm c)^).
 pose (global:=grp_homo_compose q h).
 assert (over:forall s,global s=R.quotient_hom s).
 { apply D.homs_on_generators.
   - exact (ap q (grp_unit_r a) @ qa).
   - exact (ap q (grp_unit_r c) @ qc'). }
 assert (hz:h D.central_element=z) by exact (grp_unit_r z).
 assert (detect:forall s,h s=mon_unit -> s=mon_unit).
 { intros v0 e. pose (u:=(over v0)^ @ ap q e @ grp_homo_unit q).
   destruct (D.kernel v0 u) as [p|p].
   - exact p.
   - contradiction (ne (hz^ @ ap h p^ @ e)). }
 assert (inj:forall x y:BinaryOctahedral.BinaryOctahedral.group,h x=h y -> x=y).
 { intros u t e. assert (zero:u*inv t=mon_unit).
   { apply detect. rewrite grp_homo_op,grp_homo_inv,e. apply grp_inv_r. }
   exact ((grp_inv_gV_g u t)^ @ ap (fun v=>v*t) zero @ grp_unit_l t). }
 assert (sur:forall y:G,merely (hfiber h y)).
 { intro y. pose (u:=R.lift (q y)). pose (e:=over u @ R.quotient_section (q y)).
   refine (Trunc_functor (-1) _ (compare_lifts q z kernel y (h u) e^)). intros [p|p].
   - exact (u;p^).
   - exists (BinaryOctahedral.BinaryOctahedral.multiply D.central_element u). exact (grp_homo_op h _ _ @ ap (fun g=>g*h u) hz @ p^). }
 assert (iso:IsEquiv h).
 { apply isequiv_contr_map. intro y.
   assert (thin:IsHProp (hfiber h y)).
   { apply hprop_allpath. intros [v0 p0][v1 p1]. apply path_sigma_hprop,inj. exact (p0 @ p1^). }
   simple refine (Trunc_rec _ (sur y)). exact (@contr_inhabited_hprop _ thin). }
 apply tr. exists (Build_GroupIsomorphism _ _ h iso). exact over.
Defined.
End Recognition.
End BinaryCoverRecognition.
