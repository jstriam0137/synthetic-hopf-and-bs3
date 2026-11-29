From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.WildCat Require Import Core.
From HoTT.Spaces Require Import BAut.Bool.
From HoTT.Universes Require Import TruncType BAut.
Require Import ProjectivePlane PlaneCofiber UniversalAxis PolarSignDetection.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Unset Universe Minimization ToSet.

Definition signed_labels_fiber `{Univalence}(T:two_point_sets) : T.1 <~> (T=two_point_origin).
Proof.
  refine (equiv_path_inverse _ _ oE equiv_path_sigma_hprop _ _ oE equiv_path_trunctype _ _ oE _).
  exact (equiv_equiv_inhab_baut_bool_bool true (polar_signs T)).
Defined.
Definition sign_classifier_connected `{Univalence} {A:Type}(f:A->two_point_sets)
  (c:IsConnected (Tr 0) {a:A & (f a).1}) : IsConnMap (Tr 0) f.
Proof.
  intro T. pose proof (Trunc_functor (-1) (path_sigma_hprop T two_point_origin) T.2) as w.
  strip_truncations. rewrite w.
  exact (@isconnected_equiv' (Tr 0) _ _ (equiv_functor_sigma_id (fun a=>signed_labels_fiber (f a))) c).
Defined.
Local Definition pi_on_path {A B:Type}(f:A->B)(a:A)(p:a=a) :
  fmap (pPi 1) (@Build_pMap [A,a] [B,f a] f 1) (tr p) = tr (ap f p).
Proof. change (@tr 0 _ (1 @ (ap f p @ 1))=tr (ap f p)). rewrite concat_1p,concat_p1. reflexivity. Defined.
Definition polar_loop_equality `{Univalence}(w:polar_frame_total)(p q:w=w)
  (e:ap polar_forget_signs p=ap polar_forget_signs q) : tr p = tr q :> Tr 0 (w=w).
Proof.
  apply (@equiv_inj _ _ _ (polar_sign_detects_loops w)).
  exact (pi_on_path polar_forget_signs w p @ ap tr e @ (pi_on_path polar_forget_signs w q)^).
Defined.
Local Definition ap_from_component {A Z:Type}(z:IsTrunc 1 Z)(f:A->Z){a:A}{p q:a=a}
  (h:tr p=tr q :> Tr 0 (a=a)) : ap f p=ap f q :=
  ap (Trunc_rec (@ap _ _ f a a)) h.
Definition oriented_map_kills `{Univalence}{A Z:Type}(z:IsTrunc 1 Z)
  (u:A->polar_frame_total)(s:forall x,(polar_forget_signs(u x)).1)
  (g:polar_frame_total->Z)(a:A)(p:a=a) : ap g (ap u p)=1.
Proof.
  pose (choose:=fun x:A=>(polar_forget_signs(u x);s x):sig PlaneCofiber.U).
  assert (e:ap choose p=1).
  { exact (@path2_contr _ PlaneCofiber.marked_contr _ _ (ap choose p) 1). }
  apply (ap_from_component z g (q:=idpath (u a))).
  apply polar_loop_equality.
  refine ((ap_compose u polar_forget_signs p)^ @ ap_compose choose pr1 p @ ap (ap pr1) e).
Defined.
Definition sign_surjective_kills `{Univalence}{A Z:Type}(z:IsTrunc 1 Z)
  (u:A->polar_frame_total)(c:IsConnMap (Tr 0) (polar_forget_signs o u))
  (g:polar_frame_total->Z)(a:A)(kill:forall p:a=a,ap g (ap u p)=1)
  (q:u a=u a) : ap g q=1.
Proof.
  pose (sur:=@isconnmap_ap_isconnmap _ (-1) _ _ (polar_forget_signs o u) c a a).
  simple refine (Trunc_rec _ (@center _ (sur (ap polar_forget_signs q)))). intros [p e].
  refine (_ @ kill p). apply (ap_from_component z g),polar_loop_equality.
  exact (e^ @ ap_compose u polar_forget_signs p).
Defined.
