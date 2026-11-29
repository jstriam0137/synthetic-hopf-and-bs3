From HoTT Require Import Basics Types Pointed Cubical.PathSquare.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.Spaces Require Import Spheres.
From Octonionic Require Import BRDiamond BRDiamondNaturality BRDiamondSymmetry BRDiamondExchange.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDSquareDifference.
Definition loop2 {X} (x:X):=idpath x=idpath x.
Local Definition slide {X} {x y:X} (p:x=y):(p=p)<~>loop2 x.
Proof. destruct p. apply equiv_idmap. Defined.
Definition relative {X} {x y z t:X} {p:x=y} {q:z=t} {r:x=z} {s:y=t}
  (w:PathSquare p q r s):PathSquare p q r s <~> loop2 x.
Proof.
  destruct p,q. exact (slide r oE equiv_concat_r (sq_1G^-1 w)^ _ oE sq_1G^-1).
Defined.
Definition families `{Funext} {I X:Type} (x:X)(y z t:I->X)
  (p:forall i,x=y i)(q:forall i,z i=t i)(r:forall i,x=z i)(s:forall i,y i=t i)
  (w:forall i,PathSquare (p i) (q i) (r i) (s i)):
  (forall i,PathSquare (p i) (q i) (r i) (s i)) <~> (I->loop2 x) :=
  equiv_functor_forall_id (fun i=>relative (w i)).
Local Definition vertical_sign {X}{x y:X}{r s:x=y}(a b:r=s):
  slide s (b^ @ a)=(slide r (b @ a^))^.
Proof.
  destruct a,r. cbn. rewrite !concat_p1. reflexivity.
Defined.

(** A vertical reflection acts by inversion on the actual relative
    double loop between the two marked fillers. *)
Definition flip_sign {X} {x y z t:X} {p:x=y}{q:z=t}{r:x=z}{s:y=t}
  (w d:PathSquare p q r s):
  relative (sq_flip_v w) (sq_flip_v d) =
    transport (@loop2 X) p (relative w d)^.
Proof.
  destruct p,q. cbn beta iota.
  pose (a:=sq_1G^-1 w). pose (b:=sq_1G^-1 d).
  change (slide s ((sq_1G^-1 (sq_1G b^)) @ (sq_1G^-1 (sq_1G a^))^) =
    (slide r (b @ a^))^).
  rewrite !eissect,inv_V. apply vertical_sign.
Defined.

Local Definition map_slide {X Y} (f:X->Y) {x y:X}{r:x=y}(a:r=r):
  slide (ap f r) (ap (ap f) a) = ap (ap f) (slide r a).
Proof. destruct r. reflexivity. Defined.
Local Definition sq_ap_vertical {X Y} (f:X->Y) {x y:X}{r s:x=y}(a:r=s):
  sq_ap f (sq_1G a)=sq_1G (ap (ap f) a).
Proof. destruct a,r. reflexivity. Defined.
Definition postcompose {X Y} (f:X->Y) {x y z t:X}{p:x=y}{q:z=t}{r:x=z}{s:y=t}
  (w d:PathSquare p q r s):
  relative (sq_ap f w) (sq_ap f d)=ap (ap f) (relative w d).
Proof.
  destruct p,q. revert w d. srapply (equiv_ind sq_1G). intro a.
  srapply (equiv_ind sq_1G). intro b.
  change (slide (ap f r) ((sq_1G^-1 (sq_ap f (sq_1G b))) @
    (sq_1G^-1 (sq_ap f (sq_1G a)))^) = ap (ap f)
      (slide r ((sq_1G^-1 (sq_1G b)) @ (sq_1G^-1 (sq_1G a))^))).
  rewrite !sq_ap_vertical,!eissect. refine (_ @ map_slide f (b @ a^)).
  exact (ap (slide (ap f r)) (ap_pV (ap f) b a)^).
Defined.

Definition rebase {X} {x y z t:X} {p p':x=y}{q q':z=t}{r r':x=z}{s s':y=t}
  (i:p=p')(j:q=q')(k:r=r')(l:s=s')(w d:PathSquare p q r s):
  relative (sq_GGGG i j k l w) (sq_GGGG i j k l d)=relative w d.
Proof. destruct i,j,k,l. reflexivity. Defined.
Local Definition concat2_legs {X}{x y z:X}{p p':x=y}{q q':y=z}(h:p=p')(k:q=q'):
  h @@ k = whiskerR h q @ whiskerL p' k.
Proof. destruct h,k. reflexivity. Defined.
Local Definition inverse_action {X}{x:X}(a:loop2 x): ap inverse a=a^.
Proof.
  apply moveL_V1. pose proof (concat_pV_inverse2 1 1 a) as k.
  change ((a @@ ap inverse a) @ 1 = 1) in k.
  exact ((whiskerR_p1_1 a @@ whiskerL_1p_1 (ap inverse a))^ @
    (concat2_legs a (ap inverse a))^ @ (concat_p1 _)^ @ k).
Defined.
Local Definition flat_reverse {X}{x:X} (d:PathSquare (idpath x) 1 1 1) :
  @reverse_edges X x x x x 1 1 1 1 d=d.
Proof.
  revert d. srapply (equiv_ind sq_path). intro a.
  apply (ap sq_path).
  change (1 @ ap inverse (sq_path^-1 (sq_path a))^ @ 1=a).
  rewrite eissect.
  exact (concat_p1 _ @ concat_1p _ @ inverse_action a^ @ inv_V a).
Defined.
(** Reversing both pairs of marked corners preserves the relative loop,
    transported from its original corner to the opposite corner. *)
Definition reverse_sign {X}{x x' y y':X}{p:x=y}{q:x'=y'}{r:x=y'}{s:x'=y}
  (w d:PathSquare q p^ s r^):
  relative (reverse_edges w) (reverse_edges d) =
  transport (@loop2 X) (s @ p^) (relative w d).
Proof.
  revert x x' y y' p q r s w d. srapply reverse_edges_ind. intros x d.
  exact (ap (relative (sq_path 1)) (flat_reverse d)).
Defined.

Definition mapped_edges {X Y} (f:X->Y) {x x' y y':X}
  {p:x=y}{q:x'=y'}{r:x=y'}{s:x'=y}
  {p':f x=f y}{q':f x'=f y'}{r':f x=f y'}{s':f x'=f y}
  (bp:ap f p=p')(bq:ap f q=q')(br:ap f r=r')(bs:ap f s=s')
  (w d:PathSquare p q^ r s^):
  relative (map_oriented_square f bp bq br bs w) (map_oriented_square f bp bq br bs d) =
  ap (ap f) (relative w d).
Proof. refine (rebase _ _ _ _ _ _ @ postcompose f w d). Defined.
Definition exchange_sign {X Y} (f:X->Y) {x x' y y':X}
  {p:x=y}{q:x'=y'}{r:x=y'}{s:x'=y}
  {p':f y=f x}{q':f y'=f x'}{r':f y=f x'}{s':f y'=f x}
  (bp:(ap f p)^=p')(bq:(ap f q)^=q')(br:(ap f r)^=s')(bs:(ap f s)^=r')
  (w d:PathSquare p q^ r s^):
  relative (exchange_edges f bp bq br bs w) (exchange_edges f bp bq br bs d)=
  transport (@loop2 Y) p'^ (ap (ap f) (relative w d))^.
Proof.
  refine (rebase _ _ _ _ _ _ @ flip_sign _ _ @ _).
  apply (ap (fun z=>transport (@loop2 Y) p'^ z^)).
  exact (mapped_edges f _ _ _ _ w d).
Defined.

(** The combined operation used on the actual marked BR diamonds has
    negative sign, followed by the double-loop map of the join exchange
    and the displayed change of basepoint between marked corners. *)
Definition weyl_sign {A B X Y:Type} (f:A->X)(g:B->Y){a a':A}{b b':B}
  (w d:Diamond a a' b b'):
  relative (reverse_diamond (exchange_diamond f g w))
           (reverse_diamond (exchange_diamond f g d)) =
  transport (@loop2 (Join Y X))
    ((jglue (g b) (f a))^ @ (jglue (g b) (f a') @ (jglue (g b') (f a'))^))
    (ap (ap (join_exchange_map f g)) (relative w d))^.
Proof.
  refine (reverse_sign (exchange_diamond f g w) (exchange_diamond f g d) @ _).
  refine (ap (transport (@loop2 (Join Y X)) _) (exchange_sign (join_exchange_map f g)
    (join_exchange_edge f g a b) (join_exchange_edge f g a' b')
    (join_exchange_edge f g a b') (join_exchange_edge f g a' b) w d) @ _).
  exact (transport_pp _ _ _ _)^.
Defined.
Local Notation C:=(Sphere@{Set} 1).
Definition normalized_families `{Funext} (w:NormalizedDiamond (Sphere@{Set} 0)):
  NormalizedDiamond (Sphere@{Set} 0) <~> (C->loop2 (@joinl C C South)) :=
  equiv_functor_forall_id (fun z=>relative (w z)).
End CDSquareDifference.
