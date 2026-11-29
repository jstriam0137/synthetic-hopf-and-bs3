From HoTT Require Import Basics Types HSet Truncations Pointed.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
From HoTT.Homotopy Require Import ClassifyingSpace.
From HoTT.Spaces Require Import Int.
Require Import IntegralCoefficientMap BasedDoubleAction ClassExtensionData ClassExtensionMorphism.
Local Open Scope mc_mult_scope.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module CyclicCoefficientParameter.
Module M:=ClassExtensionMorphism.ClassExtensionMorphism.
Module E:=M.E.
Definition square_class `{Univalence}(G:Group)(g:G)(Y:pType)(ty:IsTrunc 2 Y)(v:second_loops(point Y)):=
 {f:pClassifyingSpace G->*Y & let e:=E.bundle G Y ty f in
  {s:total e & prod (proj e s=g) {d:coeff e & prod (@sg_op (total e) _ s s=vert e d) (carry_second (point_eq f) d=v)}}}.
Section Coefficients.
Context `{Univalence}(G:Group)(g:G)(Z:Type)(tz:IsTrunc 2 Z)(cz:IsConnected (Tr 1) Z)
 (f:ClassifyingSpace G->Z).
Let e:=E.bundle G Z tz f.
Context (ii:GroupIsomorphism abgroup_Z (coeff e))(s:total e)(p:proj e s=g)
 (q:@sg_op (total e) _ s s=vert e(ii 1%int)).
Definition parameter (Y:pType)(ty:IsTrunc 2 Y)(v:second_loops(point Y)):square_class G g Y ty v.
Proof.
 destruct (realize_coefficient [Z,f bbase] Y cz tz ty ii v) as [h [b hit]].
 pose (m:=M.postcomposition G tz ty f h).
 exists (@Build_pMap (pClassifyingSpace G) Y (h o f) b),(map_lift m s).
 split. 1:exact (map_proj m s @ p).
 exists (map_coeff m (ii 1%int)). split.
 - exact ((grp_homo_op (map_lift m) s s)^ @ ap (map_lift m) q @ map_vert m (ii 1%int)).
 - exact hit.
Defined.
End Coefficients.
End CyclicCoefficientParameter.
