Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
From HoTT.Homotopy Require Import ClassifyingSpace.
From HoTT.Spaces Require Import Int.
Require Import CentralCoefficients ClassExtensionData.
Require DicyclicCorrections DicyclicPresentation ClassExtension AxialAbelianization.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module DicyclicClassDetection.
Module P:=DicyclicPresentation.DicyclicPresentation.
Module S:=DicyclicCorrections.DicyclicCorrections.
Module E:=ClassExtension.ClassExtension.
Module X:=AxialAbelianization.AxialAbelianization.
Section Words.
Context {G H:Group}(q:GroupHomomorphism G H)(x y:G)(a b:H)(px:q x=a)(py:q y=b).
Local Definition revword:=(grp_conj y x)*x.
Local Definition halfword (n:Int):=(y*y)*inv(grp_pow x n).
Local Definition read_rev:q revword=(grp_conj b a)*a :=
  grp_homo_op q _ _ @ ap011 (.*.) (grp_homo_conj q y x @ ap011 (fun l r=>grp_conj l r) py px) px.
Local Definition read_half (n:Int):q (halfword n)=(b*b)*inv(grp_pow a n) :=
  grp_homo_op q _ _ @ ap011 (.*.) (grp_homo_op q _ _ @ ap011 (.*.) py py)
    (grp_homo_inv q _ @ ap inv (grp_pow_natural q n x @ ap (fun l=>grp_pow l n) px)).
End Words.
Local Definition value {A:AbGroup}(s t:A):GroupHomomorphism S.lattice A :=
  eval_pair (grp_pow_homo s) (grp_pow_homo t).
Local Definition twice_l {A:AbGroup}(s t:A):value s t (2,0)%int=s*s.
Proof. change ((s*(s*mon_unit))*mon_unit=s*s). rewrite !grp_unit_r. reflexivity. Defined.
Local Definition twice_r {A:AbGroup}(s t:A):value s t (0,2)%int=t*t.
Proof. change (mon_unit*(t*(t*mon_unit))=t*t). rewrite grp_unit_r,grp_unit_l. reflexivity. Defined.
Section Quaternion.
Context `{Funext}(e:extension_data BinaryOctahedral.BinaryOctahedral.q16).
Let G:=total e.
Let A:=coeff e.
Let q:=proj e.
Let k:=vert e.
Let ker:=fiber_at_unit e.
Context (x y:G)(px:q x=P.axial)(py:q y=P.edge_q).
Local Definition rev0:grp_conj P.edge_q P.axial*P.axial=mon_unit.
Proof. apply path_sigma_hprop. reflexivity. Defined.
Local Definition half0:(P.edge_q*P.edge_q)*inv(grp_pow P.axial 4%int)=mon_unit.
Proof. apply path_sigma_hprop. reflexivity. Defined.
Local Opaque grp_pow P.edge_q P.axial.
Definition rev_defect:=ker (revword x y) (read_rev q x y P.axial P.edge_q px py @ rev0).
Definition half_defect:=ker (halfword x y 4%int) (read_half q x y P.axial P.edge_q px py 4%int @ half0).
Context (s t:A)(hs:s*s=rev_defect.1)(ht:t*t=half_defect.1).
Let l:=grp_homo_compose k (value s t).
Local Definition lift:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.q16 G.
Proof.
  apply (S.quaternion_hom l (fun a=>is_central e (value s t a)) x y).
  - exact (rev_defect.2^ @ ap k (twice_l s t @ hs)^).
  - refine ((grp_inv_gV_g (y*y) (grp_pow x 4%int))^ @ _).
    exact (ap (.*grp_pow x 4%int) (half_defect.2^ @ ap k (twice_r s t @ ht)^)).
Defined.
Definition split_if_even:{h:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.q16 G & forall a,q(h a)=a}.
Proof.
  exists lift.
  assert (proj:forall n z,q(l n*z)=q z).
  { intros n u. refine (grp_homo_op q _ _ @ _).
    exact (ap (.*q u) (over_unit e (value s t n)) @ grp_unit_l _). }
  assert (ex:q(lift P.axial)=P.axial).
  { exact (ap q (P.q16_axial _ _ _ _) @ proj _ x @ px). }
  assert (ey:q(lift P.edge_q)=P.edge_q).
  { exact (ap q (P.q16_edge _ _ _ _) @ proj _ y @ py). }
  pose (eqv:=X.on_generators (grp_homo_compose q lift) (@grp_homo_id BinaryOctahedral.BinaryOctahedral.q16) ex ey).
  exact (fun a=>ap (fun h:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.q16 BinaryOctahedral.BinaryOctahedral.q16=>h a) eqv).
Defined.
End Quaternion.
Module D:=ClassExtensionData.ClassExtensionData.
Local Opaque D.bundle.
Section Cohomology.
Context `{Univalence}(Z:Type)(hz:IsTrunc 2 Z)(f:ClassifyingSpace BinaryOctahedral.BinaryOctahedral.q16->Z).
Let e:=D.bundle BinaryOctahedral.BinaryOctahedral.q16 Z hz f.
Context (x y:total e)(px:proj e x=P.axial)(py:proj e y=P.edge_q).
Definition null_if_even (s t:coeff e)(hs:s*s=(rev_defect e x y px py).1)(ht:t*t=(half_defect e x y px py).1):
  forall a,f bbase=f a :=
  D.section_to_null BinaryOctahedral.BinaryOctahedral.q16 Z hz f (split_if_even e x y px py s t hs ht).
End Cohomology.
End DicyclicClassDetection.
