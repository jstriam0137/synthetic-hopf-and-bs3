From HoTT Require Import Basics Types HSet Truncations HFiber Pointed.
From HoTT.Colimits Require Import Pushout.
From HoTT.Homotopy Require Import Cofiber Suspension.
From HoTT.Spaces Require Import Circle Spheres.
From HoTT.WildCat Require Import Core Equiv Universe.
Require Import ProjectivePlane PlaneCofiber MooreNull HopfSpinLift.
Local Open Scope path_scope.
Module PlanePinch.
Local Definition pinch {A B:Type}(f:A->B):Cofiber f->Susp A :=
  Pushout_rec (Susp A) (fun _:B=>North) (fun _:Unit=>South) merid.
Local Definition squash {A B Z:Type}(f:A->B)(u:Cofiber f->Z)(z:Z)
  (on_base:forall v,z=u (cofib f v)) :=
  Susp_rec z (u (cf_apex f)) (fun a=>on_base (f a) @ ap u (cfglue f a)).
Local Definition via_pinch {A B Z:Type}(f:A->B)(u:Cofiber f->Z)(z:Z)
  (on_base:forall v,z=u (cofib f v)):squash f u z on_base o pinch f==u.
Proof.
  snapply Pushout_ind. 1: exact on_base. 1: intros []; reflexivity.
  intro a. refine (@transport_paths_FlFr _ _ (squash f u z on_base o pinch f) u _ _ _ _ @ _).
  apply moveR_Vp_p_inv. rewrite (ap_compose (pinch f) (squash f u z on_base)). unfold pinch. rewrite Pushout_rec_beta_pglue.
  unfold squash. rewrite Susp_rec_beta_merid, concat_p1. reflexivity.
Defined.
Local Definition circle_null `{Univalence} {Z:Type}(sc:IsConnected (Tr 1) Z)(u:Circle->Z):
  merely (forall v,u base = u v).
Proof.
  pose proof (@merely_path_is0connected _ (u base=u base)
      (@isconnected_paths _ 0 Z sc (u base) (u base)) 1 (ap u loop)) as h.
  simple refine (Trunc_functor (-1) _ h). intro l. apply apD10.
  apply (equiv_inj (equiv_Circle_rec Z)^-1). refine (path_sigma' (fun z:Z=>z=z) 1 _).
  exact (ap_const loop (u base) @ l).
Defined.
Local Definition pres `{Univalence}: real_projective_plane<~>Cofiber circle_double :=
  pointed_equiv_equiv PlaneCofiber.projective_plane_double_cofiber.
Local Definition sus:Susp Circle<~>Sphere 2 := emap Susp equiv_S1_Circle^-1%equiv.
Definition plane_pinch `{Univalence}:real_projective_plane->spin_coeff := tr o sus o pinch circle_double o pres.
Definition factor `{Univalence} (Z:Type)(sc:IsConnected (Tr 1) Z)(hz:IsTrunc 2 Z)
  (f:real_projective_plane->Z): merely {h:spin_coeff->Z & h o plane_pinch == f}.
Proof.
  pose (u:=f o pres^-1). 
  refine (Trunc_functor (-1) _ (circle_null sc (u o cofib circle_double))). intro h.
  pose (g:=squash circle_double u (u (cofib circle_double base)) h).
  exists (@Trunc_rec 2 (Sphere 2) Z hz (g o sus^-1)).
  intro x. exact (ap g (eissect sus _) @ via_pinch circle_double u _ h (pres x) @ ap f (eissect pres x)).
Defined.
End PlanePinch.
