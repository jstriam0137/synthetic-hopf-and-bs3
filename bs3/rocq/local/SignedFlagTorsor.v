Require BinaryOctahedral OctahedralAction.
From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Spaces.Finite Require Import Fin.
Require Import TorsorCoordinates.
Require OrthogonalPolePairs MarkedBaseConnectivity FlagOrbits.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Definition contraction_from_rigid_center {X:Type}(x:X)(reach:forall y, merely(x=y))
  (rigid:forall p:x=x,p=1): Contr X.
Proof. refine (Build_Contr X x _). intro y.
  assert (h:IsHProp(x=y)). { apply hprop_allpath. intros p q. destruct p. exact (rigid q)^. }
  exact (Trunc_rec idmap (reach y)).
Defined.
Module SignedFlagTorsor.
Module F:=FlagOrbits.FlagOrbits.
Module C:=MarkedBaseConnectivity.MarkedBaseConnectivity.
Module M:=C.M.
Module R:=C.R.
Module O:=OctahedralAction.OctahedralAction.
Module P:=OrthogonalPolePairs.OrthogonalPolePairs.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.
Local Definition z:O.vertex:=(O.z_axis,true).
Local Definition action (r:R.rotation):=(R.act r z,M.act r M.main_diagonal).
Local Definition carrying (v:O.vertex)(d:M.diagonal):R.rotation:=
  let test:=fun r=>BinaryOctahedral.BinaryOctahedral.eqb (action r) (v,d) in
  P.search 3 (fun t=>P.search 2 (fun j=>P.search 4 (fun i=>R.quotient (BinaryOctahedral.BinaryOctahedral.elt t j i)) test) test) test.
Local Definition carries (v:O.vertex)(d:M.diagonal):action (carrying v d)=(v,d).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. O.each_vertex v. O.enumerate_by M.all_diag_sound d. reflexivity. Qed.
Local Definition unique_at_base (r:R.rotation):r=carrying (fst (action r)) (snd (action r)).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. O.enumerate_by R.all_rot_sound r. reflexivity. Qed.
Local Definition unit_carry : carrying z M.main_diagonal=R.identity := idpath.
Local Opaque carrying M.act R.act.
Definition marked (T:R.base):=(R.vertices T * M.diagonals T)%type.
Section Classifier.
Context `{Univalence}.
Local Definition v0:=R.vertices_at_origin^-1 z.
Local Definition d0:=M.diagonals_at_origin^-1 M.main_diagonal.
Local Definition marked_origin:sig marked:=(R.origin;(v0,d0)).
Local Definition coordinates (p:marked R.origin):=(R.vertices_at_origin (fst p),M.diagonals_at_origin (snd p)).
Local Definition monodromy (r:R.rotation):
  coordinates (transport marked (torsor_turn R.rotation_group r) (v0,d0))=action r.
Proof.
  refine (ap coordinates (transport_prod (P:=R.vertices) (Q:=M.diagonals) (torsor_turn R.rotation_group r) (v0,d0)) @ _).
  apply path_prod.
  - transitivity (R.act r (R.vertices_at_origin v0));[apply R.vertex_monodromy|].
    exact (ap (R.act r) (eisretr R.vertices_at_origin z)).
  - transitivity (M.act r (M.diagonals_at_origin d0));[apply (turn_on_coordinates R.rotation_group M.act r d0)|].
    exact (ap (M.act r) (eisretr M.diagonals_at_origin M.main_diagonal)).
Defined.
Local Definition origin_read:coordinates (v0,d0)=(z,M.main_diagonal):=
  path_prod (coordinates (v0,d0)) (z,M.main_diagonal) (eisretr R.vertices_at_origin z) (eisretr M.diagonals_at_origin M.main_diagonal).
Local Definition reach (t:sig marked):merely(marked_origin=t).
Proof. destruct t as [[t p] [v d]]. revert v d. strip_truncations. destruct p. intros v d.
  pose (h:=carries (R.vertices_at_origin v) (M.diagonals_at_origin d)). apply tr.
  refine (path_sigma marked marked_origin (R.origin;(v,d)) (torsor_turn R.rotation_group _) _).
  apply (equiv_inj (equiv_functor_prod' R.vertices_at_origin M.diagonals_at_origin)).
  exact (monodromy _ @ h).
Defined.
Local Definition fixed_turn (q:R.origin=R.origin)(k:transport marked q (v0,d0)=(v0,d0)):q=1.
Proof. revert q k. equiv_intro F.turn_equiv r. intro k.
  pose (raw:=(monodromy r)^ @ ap coordinates k @ origin_read).
  refine (ap F.turn_equiv (unique_at_base r @ ap011 carrying (ap fst raw) (ap snd raw) @ unit_carry) @ F.identity_turn).
Defined.
Local Definition base_rigid (p:marked_origin=marked_origin):p=1.
Proof. pose (e:=(equiv_path_sigma marked marked_origin marked_origin)^-1%equiv).
  apply (equiv_inj e),path_sigma_hprop. exact (fixed_turn (e p).1 (e p).2).
Defined.
Definition signed_flags_contractible:Contr (sig marked):=contraction_from_rigid_center marked_origin reach base_rigid.
Definition signs_over_flags : {u:sig C.both & R.signs u.1 (fst u.2)} <~> sig marked.
Proof. snapply equiv_adjointify.
 - intros [[t [i d]] [v p]]. exact (t;(v,d)).
 - intros [t [v d]]. exact ((t;(R.forget_sign t v,d));(v;1)).
 - intros [t [v d]]. reflexivity.
 - intros [[t [i d]] [v p]]. change (R.vertices t) in v. change (R.forget_sign t v=i) in p.
   destruct p. reflexivity.
Defined.
End Classifier.
End SignedFlagTorsor.
