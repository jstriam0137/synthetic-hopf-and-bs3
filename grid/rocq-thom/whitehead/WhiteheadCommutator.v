(** The commutator comparison for the folded universal Whitehead map. *)
From HoTT Require Import Basics Types Pointed Homotopy.Wedge Homotopy.Join.Core.
From WhiteheadCell Require Import WhiteheadFiber.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section Boundary.
  Context {X : pType}.
  Local Definition fold := wedge_rec (@pmap_idmap X) (@pmap_idmap X).
  Local Definition folded := fold o whitehead_join (X:=X) (Y:=X) (point X,point X).

  Definition whitehead_fold_edge (p q : loops X) :
    ap folded (jglue p q) = q^ @ p.
  Proof.
    refine (ap_compose (whitehead_join (point X,point X)) fold (jglue p q)
      @ ap (ap fold) (@whitehead_join_beta X X (point X,point X) p q) @ _).
    rewrite !ap_pp. unfold fold. rewrite wedge_rec_beta_wglue.
    refine ((ap_compose wedge_inl (wedge_rec (@pmap_idmap X) (@pmap_idmap X)) q^)^
      @@ 1 @@ (ap_compose wedge_inr (wedge_rec (@pmap_idmap X) (@pmap_idmap X)) (p^)^)^ @ _).
    change ((ap idmap q^ @ 1) @ ap idmap (p^)^ = q^ @ p).
    rewrite !ap_idmap, concat_p1, inv_V. reflexivity.
  Defined.

  Definition whitehead_commutator (p q : loops X) :
    ap folded (jglue p q @ (jglue 1 q)^ @ jglue 1 1 @ (jglue p 1)^)
    = q^ @ p @ q @ p^.
  Proof.
    rewrite !ap_pp, !ap_V, !whitehead_fold_edge.
    rewrite !concat_p1, !concat_1p, !inv_V.
    reflexivity.
  Defined.
End Boundary.

