(** Naturality of one suspension stage of the wall chart. The two sides
    compare the same meridian in the two coefficient types. *)
From HoTT Require Import Basics Types Limits.Pullback Homotopy.Suspension.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Local Definition meridian_path `{Funext} {Z P:Type} (f:Susp Z->P) :
  (fun _:Z=>f North)=(fun _=>f South) := path_forall _ _ (fun z=>ap f (merid z)).

Local Definition meridian_post `{Funext} {Z P Q:Type} (k:P->Q) (f:Susp Z->P) :
  ap (fun g=>k o g) (meridian_path f)=meridian_path (k o f).
Proof.
  apply (equiv_inj (equiv_apD10 _ _ _)). apply path_forall. intro z.
  refine (ap10_ap_postcompose k _ z @ _). unfold meridian_path.
  exact (ap (ap k) (apD10_path_forall _ _ _ z) @ (ap_compose f k (merid z))^
    @ (apD10_path_forall _ _ _ z)^).
Defined.

Local Definition marked_pullback {A B C} (i:A->C) (j:B->C) {a a' b b'}
  (p:a=a') (q:b=b') (m:i a=j b) (m':i a'=j b')
  (s:m @ ap j q=ap i p @ m') :
  (a;b;m)=(a';b';m') :> Pullback i j.
Proof.
  destruct p,q. apply (path_sigma' _ 1),(path_sigma' _ 1).
  exact ((concat_p1 m)^ @ s @ concat_1p m').
Defined.

Local Definition commute_overlap {U V} (i:U->V) {a a' b b':U} {x x' y y':V}
  (l:a=b) (r:a'=b') (l':x=y) (r':x'=y') (m:a=a') (n:x=x')
  (w:i a=x) (w':i a'=x') (v:i b=y) (v':i b'=y')
  (at_l:w=(ap i l @ v) @ l'^) (at_r:w'=(ap i r @ v') @ r'^)
  (cross:ap i m @ w'=w @ n) :
  ap i (l^ @ (m @ (1 @ r^)^)) @ v' = v @ (l'^ @ (n @ (1 @ r'^)^)).
Proof.
  destruct l,r,l',r',m. simpl in *.
  rewrite at_l,at_r in cross. repeat rewrite concat_1p in cross.
  repeat rewrite concat_p1 in cross. hott_simpl.
Defined.

