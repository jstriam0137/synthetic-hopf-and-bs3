From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Local Open Scope path_scope.
Module CapNormalGauge.

(** The equator-vertex beta of a disk chart followed by its angular reading
    agrees with the beta of the normalized original chart, with the full
    inverse-section path retained. *)
Section Point.
Context {S Q C D:Type}(raw:Q->C)(j:D<~>C).
Local Notation read := (functor_join (idmap:S->S) j^-1).
Local Notation cap := (functor_join (idmap:S->S) raw).
Local Notation cell := (functor_join (idmap:S->S) (j^-1 o raw)).
Local Definition nested (q:Q)(c:C)(v:D)(u:raw q=c)(a:j^-1 c=v):
 ap (@joinr S D) (ap j^-1 u @ a) =
  ap read (ap (@joinr S C) u) @ ap joinr (a).
Proof.
 rewrite ap_pp. apply whiskerR.
 exact ((ap_compose j^-1 (@joinr S D) u)^ @ ap_compose (@joinr S C) read u).
Defined.
Definition angular (x:Join S Q)(q:Q)(v:D)(p:x=joinr q)(c:C)(u:raw q=c)(a:j^-1 c=v)
 (g:j^-1(raw q)=v)(agrees:g=ap j^-1 u @ a):
 ((functor_join_compose (idmap:S->S) raw (idmap:S->S) j^-1 x)^ @ ap cell p) @ ap joinr g =
 ap read (ap cap p @ ap joinr u) @ ap joinr (a).
Proof.
 rewrite agrees. revert x p. refine (paths_ind_r _ _ _).
 refine (concat_1p _ @ nested q c v u a @ _).
 exact (whiskerR (ap (fun w=>ap read w) (concat_1p (ap (@joinr S C) u))^) (ap (@joinr S D) (a))).
Defined.
End Point.
End CapNormalGauge.
