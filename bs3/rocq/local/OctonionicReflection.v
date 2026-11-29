From HoTT Require Import Basics Types Pointed.
From HoTT.Homotopy Require Import Suspension.

Local Open Scope path_scope.

Module OctonionicReflection.

Local Definition split_square {X : Type} {a b c:X}
  {p p':a=b} {q q':b=c} (s:p=p') (t:q=q') :
  s @@ t = whiskerR s q @ whiskerL p' t.
Proof. destruct s,t. reflexivity. Defined.

(** Inversion on a loop space sends a loop at the constant loop to
    its path inverse. This uses the interchange of the two loop products. *)
Definition invert_two_loop {X : Type} {x:X} (h:idpath x=idpath x) :
  ap inverse h=h^.
Proof.
  apply moveL_V1.
  refine (((whiskerR_p1_1 h)^ @@ (whiskerL_1p_1 (inverse2 h))^) @ _).
  refine ((split_square h (inverse2 h))^ @ (concat_p1 _)^ @ _).
  exact (concat_pV_inverse2 1 1 h).
Defined.

Local Definition at_poles {B:Type}{b:B}{x y:b=b}
  (north:x=1)(south:y=1)(p:x=y) :
  p^ @ (north @ (ap inverse south)^) =
  (south @ (ap inverse north)^) @ ap inverse p.
Proof.
  revert x north p. refine (paths_ind_r 1 _ _).
  revert y south. refine (paths_ind_r 1 _ _).
  intro p. exact (concat_p1 _ @ (invert_two_loop p)^ @ (concat_1p _)^).
Defined.

(** For a based map from an inhabited suspension to a loop space,
    exchanging the suspension poles acts as inversion. *)
Definition suspension_inversion {A B:Type}(a:A)(b:B)
  (f:Susp A->b=b)(north:f North=1) : forall z,f(susp_neg A z)=(f z)^.
Proof.
  pose (south:=(ap f (merid a))^ @ north).
  refine (Susp_ind_FlFr (f o susp_neg A) (inverse o f)
    (south @ (ap inverse north)^) (north @ (ap inverse south)^) _).
  intro t. refine (whiskerR (ap_compose (susp_neg A) f (merid t) @
    ap (ap f) (Susp_rec_beta_merid t) @ ap_V f (merid t)) _ @ _).
  exact (at_poles north south (ap f (merid t)) @
    whiskerL _ (ap_compose f inverse (merid t))^).
Defined.
End OctonionicReflection.
