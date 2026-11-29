From HoTT Require Import Basics Types HSet Truncations Pointed HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
From HoTT.Spaces Require Import Int.
From HoTT.Homotopy Require Import ClassifyingSpace.
Require Import ProjectivePlane HopfSpinLift CentralWordPaths CentralShifts.
Require PlaneUniversalClass UniversalDoubleClass OctahedralAbelianization ClassExtension.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module UniversalClassGenerator.
Module P:=PlaneUniversalClass.PlaneUniversalClass.
Module U:=UniversalDoubleClass.UniversalDoubleClass.
Module C:=OctahedralAbelianization.OctahedralAbelianization.
Module R:=C.R.
Module E:=ClassExtension.ClassExtension.
Section Algebra.
Context {G:Group}(k:GroupHomomorphism abgroup_Z G)(q:GroupHomomorphism G R.sign_group)
  (cen:forall i u,k i*u=u*k i)(zero:forall i,q(k i)=true)
  (non:forall u,q u=false->u*u=mon_unit->Empty).
Local Definition shift (u:G)(i:Int)(p:q u=false):q(k i*u)=false :=
  grp_homo_op q _ _ @ ap011 (@sg_op R.sign_group _) (zero i) p.
Definition primitive (u:G)(p:q u=false)(n:Int)(e:u*u=k n):
  {s:G & prod (q s=false) (s*s=k 1%int)}.
Proof.
  destruct (P.repr n) as [j [b a]].
  pose (i:=(-j)%int). pose (v:=k i*u).
  assert (sq:v*v=k (P.bit b)).
  { pose (w:=idpath:weighted k i v u).
    refine (weight_product k cen w w @ ap (k (i+i)%int *.) e @ (grp_homo_op k _ _)^ @ ap k _).
    refine (ap (fun t=>(i+i+t)%int) a @ _).
    exact (ap (fun l=>(l+(j+j+P.bit b))%int) (grp_inv_op (G:=abgroup_Z) j j)^ @
      @grp_inv_V_gg abgroup_Z (j+j)%int (P.bit b)). }
  destruct b. 1: exact (v;(shift u i p,sq)).
  exact (Empty_rec (non v (shift u i p) (sq @ grp_homo_unit k))).
Defined.
End Algebra.
Section Model.
Context `{Univalence}.
Definition signs:ClassifyingSpace R.sign_group<~>two_point_sets :=
  U.signs_equiv^-1 oE HopfSpinLift.delooping_of_two_loops (pClassifyingSpace R.sign_group) _
    (@equiv_g_loops_bg _ R.sign_group)^-1.
Variable coord:ClassifyingSpace R.sign_group<~>two_point_sets.
Definition universal:=U.universal o coord.
Local Notation f:=universal.
Local Definition no_section (s:forall x,f bbase=f x):Empty.
Proof.
  pose proof (@merely_path_is0connected _ spin_coeff (@isconnected_pred 0 _ spin_coeff_connected)
    (point spin_coeff) (f bbase)) as m.
  simple refine (Trunc_rec _ m). intro p. refine (U.nonzero _).
  exact (fun t=>p @ s (coord^-1 t) @ ap U.universal (eisretr coord t)).
Defined.
Local Definition hz:IsTrunc 2 spin_coeff := _.
Local Notation G:=(E.total_group R.sign_group spin_coeff hz f).
Local Notation A:=(E.coefficient_group R.sign_group spin_coeff hz f).
Local Notation v:=(E.vertical R.sign_group spin_coeff hz f).
Local Notation q:=(E.project R.sign_group spin_coeff hz f).
Local Definition no_involution (u:G)(p:q u=false)(sq:u*u=mon_unit):Empty.
Proof.
  refine (no_section (E.section_null R.sign_group spin_coeff hz f (C.from_sign u sq) _)).
  intros [|]. 1:exact (grp_homo_unit q). exact p.
Defined.
Definition normalized (ii:GroupIsomorphism abgroup_Z A):
  merely {s:G & prod (q s=false) (s*s=v(ii 1%int))}.
Proof.
  refine (Trunc_functor (-1) _ (E.surjects R.sign_group spin_coeff hz f spin_coeff_connected false)).
  intros [u p]. pose (j:=E.kernel R.sign_group spin_coeff hz f (u*u)
    (grp_homo_op q u u @ ap011 (@sg_op R.sign_group _) p p)).
  pose (n:=(equiv_groupisomorphism ii)^-1 j.1).
  exact (primitive (grp_homo_compose v ii) q (fun l=>E.central R.sign_group spin_coeff hz f (ii l))
    (fun l=>E.vertical_projects R.sign_group spin_coeff hz f (ii l)) no_involution u p n
    (j.2^ @ ap v (eisretr (equiv_groupisomorphism ii) j.1)^)).
Defined.
Local Definition integers_at (w:spin_coeff):merely (GroupIsomorphism abgroup_Z
  (@LoopGroup [w=w,idpath w] (@istrunc_paths spin_coeff 1 hz w w))).
Proof.
  refine (Trunc_functor (-1) _ (@merely_path_is0connected _ spin_coeff
    (@isconnected_pred 0 _ spin_coeff_connected) (point spin_coeff) w)).
  intro p. destruct p. exact P.integers.
Defined.
Definition normalized_with_chart:merely {ii:GroupIsomorphism abgroup_Z A &
  {s:G & prod (q s=false) (s*s=v(ii 1%int))}}.
Proof.
  simple refine (Trunc_rec _ (integers_at (f bbase))). intro ii.
  exact (Trunc_functor (-1) (exist _ ii) (normalized ii)).
Defined.
End Model.
End UniversalClassGenerator.
