From HoTT Require Import Basics Types HSet Truncations HFiber Pointed.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.Spaces Require Import Circle Int Spheres BAut.Bool.
From HoTT.Universes Require Import BAut TruncType.
Require Import ProjectivePlane HopfSpinLift CyclicFrameSwitch UniversalAxis.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module UniversalDoubleClass.
Local Definition double_zero (n:Int)(h:(n+n=0)%int):n=0%int.
Proof.
  pose (p:=(@grp_cancelL abgroup_Z n (-n)%int n)^-1 (h @ (int_add_neg_r n)^)).
  destruct n; try reflexivity; discriminate p.
Defined.
Local Definition circle_torsion `{Univalence} (x:Circle):forall q:x=x,q@q=1->q=1.
Proof.
  simple refine (Trunc_rec _ (merely_path_is0connected Circle base x)). intro p. destruct p.
  intros q e. pose (n:=equiv_loopCircle_int q). pose proof (eissect equiv_loopCircle_int q) as beta.
  change (loopexp loop n=q) in beta.
  pose (h:=(Circle_encode_loopexp (n+n)%int)^ @ ap (Circle_encode base) (loopexp_add loop n n @ (beta @@ beta) @ e)).
  exact (beta^ @ ap (loopexp loop) (double_zero n h)).
Defined.
Local Definition involution {X:Type}(x:X)(two:(x=x)<~>Bool) : {p:x=x & (p<>1)*(p@p=1)}%type.
Proof.
  pose (p:=two^-1 (negb (two 1))). exists p.
  assert (different:p<>1).
  { intro h. pose (q:=(eisretr two (negb (two 1)))^ @ ap two h).
    assert (neg:forall b:Bool,negb b<>b) by (intros [] bad;discriminate bad).
    exact (neg _ q). }
  split. 1: exact different.
  assert (either:forall b c:Bool,(b=c)+(b=negb c)) by (intros [] [];first [left;reflexivity|right;reflexivity]).
  destruct (either (two (p@p)) (two 1)) as [q|q]. 1:exact (equiv_inj two q).
  exfalso;apply different. apply (equiv_inj (concat p)).
  exact (equiv_inj two (q @ (eisretr two (negb (two 1)))^) @ (concat_p1 p)^).
Defined.
Local Definition detects {A B:Type}(f:A->B)(r:B->A)(h:r o f==idmap){x:A}(q:x=x)
  (z:ap f q=1):q=1.
Proof.
  apply (equiv_inj (concat (h x))).
  refine (whiskerL _ (ap_idmap q)^ @ (concat_Ap h q)^ @ _).
  exact (whiskerR (ap_compose f r q @ ap (ap r) z) _ @ concat_1p _ @ (concat_p1 _)^).
Defined.
Local Definition fiber_retract `{Funext} {Z:Type}(z:Z)(w:Z->Z)(fixes:w z=z)
  (null:forall t:{k:Z & z=w k},z=t.1):
  {f:{k:Z & z=w k}->(z=z) & {r:(z=z)->{k:Z & z=w k} & r o f==idmap}}.
Proof.
  exists (fun t=>t.2 @ (ap w (null t))^ @ fixes). exists (fun p=>(z;p @ fixes^)).
  intro t. refine (path_sigma' (fun k=>z=w k) (null t) _). rewrite transport_paths_Fr.
  exact (whiskerR (concat_pp_V _ fixes) _ @ concat_pV_p _ _).
Defined.
Local Definition path_inclusion (T:two_point_sets):BAut Bool := polar_signs T.
Local Definition signs_equiv `{Univalence}:two_point_sets<~>BAut Bool.
Proof.
  snapply equiv_adjointify. 1: exact path_inclusion.
  - intro c. change {X:HSet & merely (X=Build_HSet Bool)}.
    exists (Build_HSet c.1).
    refine (Trunc_functor (-1) _ c.2). intro p. exact (path_trunctype (equiv_path _ _ p)).
  - intro c. apply path_sigma_hprop. reflexivity.
  - intro s. apply path_sigma_hprop, path_trunctype. reflexivity.
Defined.
Definition universal `{Univalence}:two_point_sets->spin_coeff := pr1 o axial_central_two^-1 o signs_equiv.
Local Definition K:=axial_weight_kernel 2.
Local Definition k0:K:=(point spin_coeff;(point_eq (CyclicFrameSwitch.axial_pweight 2))^).
Local Definition loops_two `{Univalence}:(k0=k0)<~>Bool.
Proof.
  refine (HopfSpinLift.circle_double_fiber oE _ oE CyclicFrameSwitch.axial_kernel_loops 2 oE equiv_ap' (CyclicFrameSwitch.axial_kernel_paths 2) k0 k0).
  apply equiv_hfiber_homotopic. exact (ap10 (ap (Circle_rec Circle base) (concat_1p loop @@ 1))).
Defined.
Definition nonzero `{Univalence}: (forall t,point spin_coeff=universal t)->Empty.
Proof.
  intro n. pose (e:=axial_central_two^-1 oE signs_equiv).
  assert (null:forall t:K,point spin_coeff=t.1) by (intro t;exact (n (e^-1 t) @ ap pr1 (eisretr e t))).
  destruct (fiber_retract (point spin_coeff) (axial_weight 2) (point_eq (CyclicFrameSwitch.axial_pweight 2)) null) as [f [r sec]].
  destruct (involution k0 loops_two) as [p [apart sq]].
  pose (to_c:=pointed_equiv_equiv CyclicFrameSwitch.axial_circle_coordinates).
  apply apart, (detects f r sec).
  apply (equiv_inj (ap to_c^-1)).
  refine (circle_torsion _ _ ((ap_pp _ _ _)^ @ ap (ap to_c^-1) ((ap_pp f p p)^ @ ap (ap f) sq))).
Defined.
Local Definition cover_connected `{Univalence}:IsConnMap (Tr 1) (@pr1 _ plane_family).
Proof.
  apply conn_map_pr1. intro t. simple refine (Trunc_rec _ t.2). intro p.
  pose (q:=path_sigma_hprop t two_point_origin p). rewrite q.
  exact (@isconnected_equiv' (Tr 1) _ _ ProjectivePlane.sphere_to_plane_fiber (isconnected_sn 0)).
Defined.
Definition nonzero_on_plane `{Univalence} :
  (forall x:real_projective_plane,point spin_coeff=universal x.1)->Empty.
Proof.
  intro h. apply nonzero. 
  exact ((@equiv_o_conn_map (Tr 1) _ _ _ (@pr1 _ plane_family) cover_connected
    (fun t=>point spin_coeff=universal t) (fun t=>_))^-1 h).
Defined.
End UniversalDoubleClass.
