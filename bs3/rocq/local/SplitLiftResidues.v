Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace.
From HoTT.Spaces Require Import Int.
Require Import ClassExtensionData CentralShifts CentralWordPaths.
Require RelativeClassSection DicyclicClassDetection OctahedralAbelianization.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module SplitLiftResidues.
Module Q:=DicyclicClassDetection.DicyclicClassDetection.
Module P:=Q.P.
Module S:=Q.S.
Module C:=OctahedralAbelianization.OctahedralAbelianization.
Module R:=C.R.
Module L:=RelativeClassSection.RelativeClassSection.
Module D:=ClassExtensionData.ClassExtensionData.
Definition compare {G:Group}(e:extension_data G)(x y:total e)(p:proj e x=proj e y):
  {u:coeff e & weighted (vert e) u x y}.
Proof.
  pose (q:=proj e). pose (a:=fiber_at_unit e (x*inv y) (grp_homo_op q _ _ @
    ap011 (.*.) p (grp_homo_inv q y) @ grp_inv_r _)).
  exists a.1. exact ((grp_inv_gV_g x y)^ @ ap (.*y) a.2^).
Defined.
Local Definition power2 {G:Group}(x:G):grp_pow x 2%int=x*x:=ap (x *.) (grp_unit_r x).
Local Definition power4 {G:Group}(x:G):grp_pow x 4%int=(x*x)*(x*x).
Proof. change (x*(x*(x*(x*mon_unit)))=(x*x)*(x*x)). rewrite grp_unit_r. apply grp_assoc. Defined.
Local Definition sqprod {A:AbGroup}(a b:A):(a*b)*(a*b)=(a*a)*(b*b) :=
  (power2 _)^ @ grp_pow_mul 2%int a b (abgroup_commutative A a b) @ ap011 (.*.) (power2 a) (power2 b).
Local Definition revcoeff {A:AbGroup}(s t:A):((t*s)*inv t)*s=s*s.
Proof. apply (ap (.*s)). exact (ap (.*inv t) (abgroup_commutative A t s) @ grp_inv_gg_V _ _). Defined.
Local Definition halfcoeff {A:AbGroup}(s t:A):(t*inv(s*s))*(t*inv(s*s))=(t*t)*inv(grp_pow s 4%int).
Proof. refine (sqprod t (inv(s*s)) @ ap (t*t *.) _).
  exact ((grp_inv_op (s*s) (s*s))^ @ ap inv (power4 s)^). Defined.
Section Quaternion.
Context (e:extension_data BinaryOctahedral.BinaryOctahedral.q16)(inj:forall u v:coeff e,vert e u=vert e v->u=v)
  (h:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.q16 (total e))(over:forall g,proj e(h g)=g)
  (x y:total e)(px:proj e x=P.axial)(py:proj e y=P.edge_q).
Let r:=h P.axial. Let b:=h P.edge_q.
Let sx:=compare e x r (px @ (over _)^).
Let sy:=compare e y b (py @ (over _)^).
Local Notation k:=(vert e).
Local Notation cen:=(is_central e).
Local Notation mul:=(weight_product k cen).
Let re:=Q.rev_defect e x y px py.
Let de:=Q.half_defect e x y px py.
Local Definition revbase:Q.revword r b=mon_unit :=
  (Q.read_rev h P.axial P.edge_q r b idpath idpath)^ @ ap h Q.rev0 @ grp_homo_unit h.
Local Definition halfbase:Q.halfword r b 4%int=mon_unit :=
  (Q.read_half h P.axial P.edge_q r b idpath idpath 4%int)^ @ ap h Q.half0 @ grp_homo_unit h.
Definition even_on_section:prod {v:coeff e & v*v=re.1} {v:coeff e & v*v=de.1}.
Proof.
  split.
  - exists sx.1. apply inj.
    pose (p:=mul (mul (mul sy.2 sx.2) (S.inverse_weight k cen sy.2)) sx.2).
    exact (ap k (revcoeff sx.1 sy.1)^ @ (grp_unit_r _)^ @
      ap (k _ *.) revbase^ @ p^ @ re.2^).
  - exists (sy.1*inv(sx.1*sx.1)). apply inj.
    pose (p:=mul (mul sy.2 sy.2) (S.inverse_weight k cen (S.power_weight k cen sx.2 4%int))).
    exact (ap k (halfcoeff sx.1 sy.1) @ (grp_unit_r _)^ @ ap (k _ *.) halfbase^ @ p^ @ de.2^).
Defined.
End Quaternion.
Section Sign.
Context (e:extension_data R.sign_group)(u:total e)(p:proj e u=false).
Let q:=proj e. Let k:=vert e.
Definition defect:=fiber_at_unit e (u*u) (grp_homo_op q u u @ ap011 (@sg_op R.sign_group _) p p).
Definition split_if_even (a:coeff e)(v:a*a=defect.1):{h:GroupHomomorphism R.sign_group (total e) & forall x,q(h x)=x}.
Proof.
  pose (b:=inv a). pose (s:=k b*u). pose (w:=idpath:weighted k b s u).
  assert (sq:s*s=mon_unit).
  { refine (weight_product k (is_central e) w w @ ap (k(b*b) *.) defect.2^ @ (grp_homo_op k _ _)^ @ _).
    refine (ap k (_ @ grp_inv_l (a*a)) @ grp_homo_unit k).
    exact (ap011 (.*.) (grp_inv_op a a)^ v^). }
  exists (C.from_sign s sq). intros [|]. 1:exact (grp_homo_unit q).
  exact (grp_homo_op q _ u @ ap011 (@sg_op R.sign_group _) (over_unit e b) p).
Defined.
Definition even_if_section (inj:forall a b:coeff e,k a=k b->a=b)(h:GroupHomomorphism R.sign_group (total e))
  (over:forall x,q(h x)=x):{a:coeff e & a*a=defect.1}.
Proof.
  pose (a:=compare e u (h false) (p @ (over _)^)). exists a.1. apply inj.
  pose (w:=weight_product k (is_central e) a.2 a.2).
  pose (sq:=(grp_homo_op h false false)^ @ grp_homo_unit h).
  exact ((grp_unit_r _)^ @ ap (k _ *.) sq^ @ w^ @ defect.2^).
Defined.
End Sign.
Local Opaque D.bundle L.zero.
Section QuaternionClasses.
Context `{Univalence}(Z:Type)(hz:IsTrunc 2 Z)(f:ClassifyingSpace BinaryOctahedral.BinaryOctahedral.q16->Z).
Let b:=D.bundle BinaryOctahedral.BinaryOctahedral.q16 Z hz f.
Context (x y:total b)(px:proj b x=P.axial)(py:proj b y=P.edge_q).
Definition quaternion_even (n:L.zero f):=
 let s:=L.split BinaryOctahedral.BinaryOctahedral.q16 Z hz f n in
 even_on_section b (L.faithful BinaryOctahedral.BinaryOctahedral.q16 Z hz f) s.1 s.2 x y px py.
End QuaternionClasses.
Section SignClasses.
Context `{Univalence}(Z:Type)(hz:IsTrunc 2 Z)(f:ClassifyingSpace R.sign_group->Z).
Let b:=D.bundle R.sign_group Z hz f.
Context (u:total b)(pu:proj b u=false).
Definition sign_null (a:coeff b)(h:a*a=(defect b u pu).1):L.zero f:=
  D.section_to_null R.sign_group Z hz f (split_if_even b u pu a h).
Definition sign_even (n:L.zero f):=
 let s:=L.split R.sign_group Z hz f n in
 even_if_section b u pu (L.faithful R.sign_group Z hz f) s.1 s.2.
End SignClasses.
End SplitLiftResidues.
