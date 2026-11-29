From HoTT Require Import Basics Types HSet Truncations HFiber.
Local Open Scope path_scope.

(** The kernel of an identity-type map for a dependent sum consists of
    vertical paths.  For the pullback of a path fibration, these are
    double loops in the target and act centrally in every based loop group. *)
Module SecondClassKernel.
Definition path_lifts {B:Type}(P:B->Type){x y:B}(s:P x)(t:P y)(p:x=y) :
  (transport P p s=t) <~> hfiber (@ap _ _ (@pr1 B P) (x;s) (y;t)) p.
Proof.
  pose (e:=equiv_path_sigma P (x;s) (y;t)).
  refine (_ oE hfiber_fibration p (fun l:x=y=>transport P l s=t)).
  refine (@equiv_functor_hfiber2 _ _ _ _ pr1 (ap pr1) e equiv_idmap _ p p 1).
  intros [l h]. exact (ap_pr1_path_sigma l h)^.
Defined.
Section Pullback.
Context {B Z:Type} (f:B->Z)(b:B).
Definition fiber (x:B) := f b=f x.
Definition basepoint : sig fiber := (b;idpath (f b)).
Local Notation z := (f b).
Local Notation E := (sig fiber).
Definition vertical (k:idpath z=idpath z) : basepoint=basepoint := ap (exist fiber b) k.
Definition vertical_kernel : (idpath z=idpath z) <~> hfiber
  (@ap _ _ (@pr1 B fiber) basepoint basepoint) (idpath b) :=
  path_lifts fiber (idpath z) (idpath z) (idpath b).
Definition vertical_formula (k:idpath z=idpath z):vertical k=(vertical_kernel k).1 :=
  ap_exist fiber b _ _ k.
Definition vertical_concat (k l:idpath z=idpath z): vertical(k@l)=vertical k @ vertical l :=
  ap_pp _ k l.
Definition kernel_element (u:basepoint=basepoint)(over:ap pr1 u=1) :
  {k:idpath z=idpath z & vertical k=u}.
Proof.
  pose (v:=(u;over):hfiber (@ap _ _ (@pr1 B fiber) basepoint basepoint) (idpath b)).
  exists (vertical_kernel^-1 v).
  exact (vertical_formula _ @ ap pr1 (eisretr vertical_kernel v)).
Defined.
Local Definition action (k:idpath z=idpath z)(x:E) : x=x :=
  ap (exist fiber x.1) ((concat_1p x.2)^ @ whiskerR k x.2 @ concat_1p x.2).
Local Definition at_base (k:idpath z=idpath z):action k basepoint=vertical k.
Proof.
  exact (ap (ap (exist fiber b)) (whiskerR_p1 k)).
Defined.
Definition central (k:idpath z=idpath z)(u:basepoint=basepoint):u @ vertical k=vertical k @ u.
Proof.
  rewrite <- at_base, <- (ap_idmap u).
  exact (concat_Ap (action k) u).
Defined.
Definition lifts `{Univalence} (sc:IsConnected (Tr 1) Z) (l:b=b):
  merely (hfiber (@ap _ _ (@pr1 B fiber) basepoint basepoint) l).
Proof.
  apply (Trunc_functor (-1) (path_lifts fiber (idpath z) (idpath z) l)).
  exact (@merely_path_is0connected _ (z=z) (@isconnected_paths _ 0 Z sc z z) _ _).
Defined.
End Pullback.
End SecondClassKernel.
