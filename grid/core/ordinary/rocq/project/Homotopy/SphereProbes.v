(** Synthetic equivalence probes for every sphere, including S0.
    The positive-dimensional proof is reused from C. Uniform loop
    charts are required only for these probe targets, never assumed of
    the sphere whose H-space structure is being constructed. *)
From HoTT Require Import Basics Types Pointed HFiber Truncations Cubical.DPath
  Homotopy.Suspension Homotopy.BlakersMassey Homotopy.HSpace.Core
  Homotopy.HSpaceS1 Spaces.Spheres.
From SyntheticHopf Require Import Homotopy.RetractNormalization.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Open Scope trunc_scope.
Section Probes.
  Context `{Univalence}.
  Local Definition equal_lifts {A B} (q:A->B) (h:IsConnMap 0 q) (x y:A) (p:q x=q y) : merely (x=y).
  Proof.
    pose (l:=(x;p):hfiber q (q y)). pose (r:=(y;idpath):hfiber q (q y)).
    exact (Trunc_functor (-1) (@ap _ _ pr1 l r)
      (@center _ (@isconnected_paths _ (-1) _ (h (q y)) l r))).
  Defined.
  Definition detects_by_connected_post {A T:Type} (q:A->T)
    (h:IsConnMap 0 (fun f:A->A=>q o f)) (u:A->A) (test:IsEquiv (fun f:A->T=>f o u)) : IsEquiv u.
  Proof.
    pose (e:=Build_Equiv _ _ _ test). pose (v':=e^-1 q).
    pose proof (@merely_isconnected (-1) _ (h v')) as v. strip_truncations.
    destruct v as [v s]. pose (postq:=fun f:A->A=>q o f).
    assert (l':postq (v o u)=postq idmap) by exact (ap e s @ eisretr e q).
    pose proof (equal_lifts postq h (v o u) idmap l') as l. strip_truncations.
    assert (r':postq (u o v)=postq idmap).
    { apply (equiv_inj e). exact (ap (fun g=>q o u o g) l). }
    pose proof (equal_lifts postq h (u o v) idmap r') as r. strip_truncations.
    exact (isequiv_adjointify u v (ap10 r) (ap10 l)).
  Defined.

  Local Definition connected_dpath {I:Type} (P:I->Type) (n:nat)
    {a b:I} (p:a=b) (c:IsConnected n (P b)) (s:P a) (t:P b) :
    IsConnected n.-1 (DPath P p s t).
  Proof. destruct p. exact (@isconnected_paths _ n.-1 (P a) c s t). Defined.

  Fixpoint merely_sphere_section (n:nat) : forall P:Sphere n->Type,
    (forall z,IsConnected n.-1 (P z)) -> merely (forall z,P z).
  Proof.
    destruct n as [|n]; intros P c.
    - pose proof (@merely_isconnected (-2) _ (c North)) as l.
      pose proof (@merely_isconnected (-2) _ (c South)) as r.
      strip_truncations.
      exact (tr (Susp_ind P l r (fun z:Empty=>Empty_rec z))).
    - pose proof (@merely_isconnected n.-1 _ (c North)) as l.
      pose proof (@merely_isconnected n.-1 _ (c South)) as r.
      strip_truncations.
      refine (Trunc_functor _ (Susp_ind P l r) _).
      exact (merely_sphere_section n (fun z=>DPath P (merid z) l r)
        (fun z=>connected_dpath P n (merid z) (c South) l r)).
  Defined.

  Definition connected_sphere_sections (n:nat) (P:Sphere n->Type)
    (c:forall z,IsConnected n (P z)) : IsConnected 0 (forall z,P z).
  Proof.
    refine (@isconnected_isconnected_allpath _ (-1) _
      (merely_sphere_section n P (fun z=>@isconnected_pred' n _ (c z))) _).
    intros f g. apply (contr_inhabited_hprop (merely (f=g))).
    refine (Trunc_functor _ (path_forall f g) _).
    exact (merely_sphere_section n (fun z=>f z=g z)
      (fun z=>@isconnected_paths _ n.-1 _ (c z) _ _)).
  Defined.

  Definition connected_sphere_post (n:nat) {A B:Type} (q:A->B)
    (h:IsConnMap n q) : IsConnMap 0 (fun f:Sphere n->A=>q o f).
  Proof.
    intro g.
    exact (isconnected_equiv' (Tr 0) _
      (hfiber_functor_forall_id (fun _:Sphere n=>q) g)^-1
      (connected_sphere_sections n (fun z=>hfiber q (g z)) (fun z=>h (g z)))).
  Defined.

  Definition high_sphere_probe (k:nat) := loops (psusp (psphere (S (S k)))).
  Definition high_sphere_probe_loops (k:nat) :
    uniform_loops (high_sphere_probe k)
      (point (high_sphere_probe k)=point (high_sphere_probe k)).
  Proof.
    apply loops_of_translations. intro p.
    exact (Build_pEquiv' (equiv_concat_l p _) (concat_p1 p)).
  Defined.

  Definition high_sphere_probe_detects (k:nat)
    (u:Sphere (S (S k))->Sphere (S (S k)))
    (test:IsEquiv (fun f:Sphere (S (S k))->high_sphere_probe k=>f o u)) :
    IsEquiv u.
  Proof.
    pose (q:=loop_susp_unit (psphere (S (S k)))).
    assert (enough:IsConnMap (S (S k)) q).
    { apply (isconnmap_pred_add k.-2).
      rewrite 2 trunc_index_add_succ.
      change (IsConnMap (Tr (k +2+ k)) q).
      exact (@conn_map_loop_susp_unit _ k (psphere (S (S k))) (isconnected_sn k)). }
    exact (detects_by_connected_post q (connected_sphere_post (S (S k)) q enough) u test).
  Defined.

  Local Instance circle_connected : IsConnected 0 (psphere 1) := isconnected_sn (-1).
  Definition circle_probe_loops : uniform_loops (Sphere 1)
    (point (psphere 1)=point (psphere 1)).
  Proof.
    apply (loops_of_translations (psphere 1)). intro x.
    exact (Build_pEquiv' (@equiv_hspace_left_op (psphere 1) hspace_s1 x _)
      (@hspace_right_identity (psphere 1) hspace_s1 x)).
  Defined.

  Definition self_map_probe_detects {A:Type} (u:A->A)
    (test:IsEquiv (fun f:A->A=>f o u)) : IsEquiv u.
  Proof.
    pose (e:=Build_Equiv _ _ _ test).
    pose (v:=e^-1 idmap).
    assert (l:v o u=idmap) by exact (eisretr e idmap).
    assert (r:u o v=idmap).
    { apply (equiv_inj e). exact (ap (fun g=>u o g) l). }
    exact (isequiv_adjointify u v (ap10 r) (ap10 l)).
  Defined.

  Record SphereProbe (n:nat) := {
    probe_space : Type;
    probe_loop_space : Type;
    probe_uniform_loops : uniform_loops probe_space probe_loop_space;
    probe_detects : forall u:Sphere n->Sphere n,
      IsEquiv (fun f:Sphere n->probe_space=>f o u) -> IsEquiv u
  }.

  Definition positive_sphere_probe (k:nat) : SphereProbe (S k).
  Proof.
    destruct k as [|k].
    - exact (Build_SphereProbe 1 (Sphere 1)
        (point (psphere 1)=point (psphere 1)) circle_probe_loops
        (fun u=>self_map_probe_detects u)).
    - exact (Build_SphereProbe (S (S k)) (high_sphere_probe k)
        (point (high_sphere_probe k)=point (high_sphere_probe k))
        (high_sphere_probe_loops k) (high_sphere_probe_detects k)).
  Defined.

  Definition zero_sphere_probe_loops : uniform_loops (Sphere 0) Unit.
  Proof.
    intro x. exact (@equiv_contr_unit (x = x) (contr_inhabited_hprop (x = x) idpath)).
  Defined.

  Definition sphere_probe (n : nat) : SphereProbe n.
  Proof.
    destruct n as [|n].
    - exact (Build_SphereProbe 0 (Sphere 0) Unit zero_sphere_probe_loops
        (fun u => self_map_probe_detects u)).
    - exact (positive_sphere_probe n).
  Defined.
End Probes.

