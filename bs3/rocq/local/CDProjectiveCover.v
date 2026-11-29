From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join Suspension HSpace.
From HoTT.Spaces Require Import Circle Spheres.
From HoTT.WildCat Require Import Core Universe Equiv.
Require Import ProjectivePlane.
Require PlaneMonodromy PlaneCofiber HopfSpinLift TorusClass WindingClutch SuspendedComplexHopf.
Require QuaternionicMultiplicationComparison MixedQuaternionicObstruction CayleyDicksonAttachment.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDProjectiveCover.
Module Hopf := SuspendedComplexHopf.SuspendedComplexHopf.
Module Product := QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.

Definition double_cover : psphere 2 ->* real_projective_plane :=
  pfib antipodal_cover_classifier o* projective_plane_double_cover.

Section CoverGeometry.
Context `{Univalence}.
Local Notation O2 := two_point_origin.
Local Notation U := PlaneCofiber.U.
Local Notation J := PlaneCofiber.J.
Local Notation L := PlaneCofiber.line.
Local Notation Q := (J O2).
Local Notation marked := (sig U).
Local Definition northmark : marked := (O2;true).
Local Definition southmark : marked := (O2;false).
Let switch : northmark=southmark := @path_contr _ PlaneCofiber.marked_contr _ _.
Let V (v:marked):=J v.1.
Let change (q:Q):transport V switch q=q.
Proof.
  refine (transport_compose idmap V switch q @ _).
  apply (fun h:ap V switch=1=>transport2 idmap h q).
  exact (ap_compose (fun v:marked=> U v.1) (fun T:Type=>Join T T) switch @
    PlaneMonodromy.square_action (ap (fun v:marked=> U v.1) switch)).
Defined.
Let moving (q:Q) : @paths (sig V) (northmark;q) (southmark;q) :=
  path_sigma V (northmark;q) (southmark;q) switch (change q).
Let forget (z:sig V):L := (z.1.1;z.2).
(** Changing the marked member of the doubleton induces a free loop of
    the projective line over each equator point. Since the line is a
    circle, this field of loops extends over the entire line. *)
Let turn (q:Q) : (O2;q)=(O2;q) :> L := ap forget (moving q).

Let line_circle:=PlaneCofiber.read_equiv oE PlaneCofiber.collapse_line.
Let line_loops:=WindingClutch.equator_coordinates oE equiv_S1_Circle^-1 oE line_circle.
Let flat_line (w:L) := TorusClass.TorusClass.loop_at_loop (pTr 2 (psphere 2)) (line_loops w)
  oE equiv_ap line_loops w w.
Let initial:=PlaneCofiber.to_square base.
Let oriented (w:L):w=w:=(flat_line w)^-1 (flat_line (O2;initial) (turn initial)).
Let orient_turn: forall q:Q,oriented (O2;q)=turn q.
Proof.
  assert (IsTrunc 1 L) by exact (istrunc_equiv_istrunc _ line_circle^-1).
  equiv_intro PlaneCofiber.to_square q. revert q. snapply Circle_ind.
  - exact (eissect (flat_line (O2;initial)) _).
  - apply path_ishprop.
Defined.

Local Definition expanded : real_projective_plane <~> {X:two_point_sets & Join (U X) (J X)} :=
  equiv_functor_sigma_id (fun X=>equiv_join_powers (U X) 2).

Section Read.
Context {Z:Type} (f:real_projective_plane->Z).
Local Definition raw (X:two_point_sets) (w:Join (U X) (J X)):=f(expanded^-1 (X;w)).
Local Definition A (v:marked):=raw v.1 (joinl v.2).
Local Definition E (w:L):=raw w.1 (joinr w.2).
Local Definition Hm (v:sig V):A v.1=E(forget v) := ap (raw v.1.1) (jglue v.1.2 v.2).
Local Definition n (q:Q):=Hm (northmark;q).
Local Definition s (q:Q):=Hm (southmark;q).
Local Definition a : A northmark=A southmark:=ap A switch.
Definition hemispheres (q:Q):n q @ ap E (turn q)=a @ s q.
Proof.
  refine (whiskerL (n q) (ap_compose forget E (moving q))^ @ _).
  refine ((concat_Ap Hm (moving q))^ @ _).
  refine (whiskerR _ (s q)).
  exact (ap_compose pr1 A (moving q) @ ap (ap A)
    (@ap_pr1_path_sigma _ V (northmark;q) (southmark;q) switch (change q))).
Defined.
End Read.
Section LoopTarget.
Context {Y:pType} (f:real_projective_plane->loops Y).
Local Notation raw := (raw f).
Local Notation A := (A f).
Local Notation E := (E f).
Local Notation n := (n f).
Local Notation s := (s f).
Local Notation a := (a f).
Local Notation flat := (TorusClass.TorusClass.loop_at_loop Y).
Let N:=A northmark.
Let S:=A southmark.
Let K (v:L):N=N := (flat N)^-1 (flat (E v) (ap E (oriented v))^).
(** Trivializing the free loops of a loop space removes the dependence
    on the path from the pole to the equator. *)
Local Definition unbase {x y:loops Y}(p:x=y)(d:y=y):
  (flat x)^-1 (flat y d) @ p = p @ d.
Proof. destruct p. rewrite eissect. exact (concat_p1 _ @ (concat_1p _)^). Defined.
Local Definition cross_formula (q:Q):
  n q @ (s q)^ = K (O2;q) @ a.
Proof.
  pose (d:=ap E (turn q)).
  assert (h:K (O2;q) @ n q = n q @ d^).
  { unfold K. rewrite (orient_turn q). apply unbase. }
  assert (sq:n q @ d = a @ s q) by exact (hemispheres f q).
  symmetry. apply moveL_pV. rewrite concat_pp_p, <- sq, <- concat_pp_p, h.
  exact (concat_pp_p _ _ _ @ whiskerL _ (concat_Vp d) @ concat_p1 _).
Defined.
Let through (u:Circle) := K(line_circle^-1 u).
Let g (u:Circle) : N=N := through u @ (through base)^.
Let t : N=S := through base @ a.
Let lifted (q:Circle):=PlaneCofiber.to_square q.
(** The equator projects to the projective line with degree two. *)
Let meridian_twice (c:Circle) :
  n (lifted c) @ (s (lifted c))^ = (g c @ g c) @ t.
Proof.
  refine (cross_formula (lifted c) @ _).
  assert (j:K (O2;lifted c)=through (PlaneCofiber.double c)).
  { unfold through. apply (ap K). apply (equiv_inj line_circle).
    exact (PlaneCofiber.winds_twice c @ (eisretr line_circle _)^). }
  rewrite j. unfold t. rewrite <- (HopfSpinLift.circle_double_to_square N g
    (concat_pV (through base)) c).
  symmetry. unfold g.
  exact (concat_pp_p _ _ _ @ whiskerL _ ((concat_pp_p _ _ _)^ @
    whiskerR (concat_Vp (through base)) a @ concat_1p a)).
Defined.

Local Notation Z := (Susp Circle).
Let top (u:Z):Join Bool Q:=susp_to_join Q (functor_susp lifted u).
Let read (u:Z):=raw O2 (top u).
Local Definition read_edge (c:Circle):ap read (merid c)=(g c @ g c) @ t.
Proof.
  refine (ap_compose top (raw O2) (merid c) @ _).
  unfold top. rewrite (ap_compose (functor_susp lifted) (susp_to_join Q)).
  rewrite (functor_susp_beta_merid lifted c).
  unfold susp_to_join. rewrite (@Susp_rec_beta_merid Q (Join Bool Q) _ _ _ (lifted c)), ap_pp, ap_V.
  apply meridian_twice.
Defined.

Let flatmap (y:loops Y):loops Y:=N^ @ y.
Let north0 : flatmap N=1 := concat_Vp N.
Let Lg (c:Circle): idpath (point Y) = 1 :=
  (north0^ @ ap flatmap (g c)) @ north0.
Let T : idpath (point Y)=flatmap S := north0^ @ ap flatmap t.
Let root := @Susp_rec Circle (loops Y) 1 1 Lg.
Let doubled (u:Z):=root u @ root u.

Local Definition squaring {p : idpath (point Y)=1} :
  ap (fun z:loops Y=>z@z) p=p@p.
Proof.
  pose (h:=PlaneMonodromy.ap_binary_family (@concat Y _ _ _) idmap idmap p).
  rewrite (ap_idmap p), ap011_is_ap in h.
  refine (h @ _).
  exact (ap_homotopic_id (@concat_p1 Y _ _) p @@ ap_homotopic_id (@concat_1p Y _ _) p @
       ((concat_p1 _ @ concat_1p p) @@ (concat_p1 _ @ concat_1p p))).
Defined.
Local Definition normalize_edges {P:Type}{v w z:P} (p:v=w) (d:v=v) (t':v=z):
  (((p^ @ d) @ p) @ ((p^ @ d) @ p)) @ (p^ @ t') = p^ @ ((d@d)@t').
Proof. destruct p. hott_simpl. Defined.
Local Definition read_square (u:Z) : doubled u=flatmap (read u).
Proof.
  revert u. snapply Susp_ind_FlFr.
  - exact north0^.
  - exact T.
  - intro c.
    pose (m:=ap_compose read flatmap (merid c) @ ap (ap flatmap) (read_edge c) @
      ap_pp flatmap (g c @ g c) t @ whiskerR (ap_pp flatmap (g c) (g c)) (ap flatmap t)).
    pose (sq:=ap_compose root (fun z:loops Y=>z@z) (merid c) @
      ap (ap (fun z:loops Y=>z@z)) (@Susp_rec_beta_merid Circle (loops Y) 1 1 Lg c)
      @ @squaring (Lg c)).
    exact (whiskerR sq T @ normalize_edges north0 (ap flatmap (g c)) (ap flatmap t) @
      whiskerL north0^ m^).
Defined.
Let circle_to_join : Z <~> Join Bool Q :=
  (equiv_join_susp Q)^-1 oE emap Susp PlaneCofiber.to_square.
Let sphere_chart : psphere 2 <~> Z :=
  circle_to_join^-1 oE equiv_join_powers Bool 2 oE ProjectivePlane.sphere_to_plane_fiber.
Local Notation cover:=double_cover.
Let read_chart (u:psphere 2):read (sphere_chart u)=f(cover u).
Proof.
  refine (ap (raw O2) (eisretr circle_to_join _) @ _).
  exact (ap f (eissect expanded (cover u))).
Defined.
Let sqrt (u:psphere 2):loops Y := root(sphere_chart u).
Let sqrt_north:sqrt North=1 := 1.
Let cover_square (u:psphere 2):sqrt u @ sqrt u=flatmap (f(cover u)) :=
  read_square (sphere_chart u) @ ap flatmap (read_chart u).

(** Every loop-valued map on the projective plane kills the composite
    of the complex Hopf projection and the projective double cover. *)
Definition projective_hopf_null (x:psphere 3):
  f(cover (SuspendedComplexHopf.SuspendedComplexHopf.eta x))=f(cover North).
Proof.
  apply (equiv_inj (equiv_concat_l N^ (point Y))).
  refine ((cover_square _)^ @ _ @ (cover_square North)).
  exact (SuspendedComplexHopf.SuspendedComplexHopf.pullback_square
    (fun _:Unit=>sqrt) (fun _=>sqrt_north) tt x).
Defined.
End LoopTarget.
End CoverGeometry.

Section SuspendedProjection.
Context `{Univalence}.
Let composite:=double_cover o* Hopf.eta.
Definition suspended_projective_hopf_null :
  fmap psusp composite=pconst.
Proof.
  pose (adj:=loop_susp_adjoint (psphere 3) (psusp real_projective_plane)).
  apply (equiv_inj adj). refine (_ @ (point_eq adj)^).
  apply Product.based_null. intro x.
  exact ((loop_susp_unit_natural composite x)^ @
    projective_hopf_null (loop_susp_unit real_projective_plane) x @
    point_eq (loop_susp_unit real_projective_plane)).
Defined.
End SuspendedProjection.

Section Comparison.
Context `{Univalence} {B:pType} (e:psphere@{Set} 3 <~>* loops B).
Context (k:psphere@{Set} 3 -> real_projective_plane -> loops B)
  (factor:forall a x, Hopf.middle_difference e a x=k a (double_cover (Hopf.eta x))).
Local Definition residual_null (a x:psphere@{Set} 3) : Hopf.middle_difference e a x=1 :=
  factor a x @ projective_hopf_null (k a) x @
  (projective_hopf_null (k a) (point (psphere 3)))^ @
  (factor a (point (psphere 3)))^ @ Hopf.middle_unit e a.
Local Definition undo {W:Type}{u v w:W}(p:u=v)(q:v=w)(r:u=w):
  (p^ @ r) @ q^=1 -> r=p@q.
Proof. destruct p,q. intros h. rewrite concat_1p, concat_p1 in h. exact h. Defined.
Definition agreement_from_projective_descent : Product.agreement e.
Proof.
  intros a x. apply (equiv_inj e).
  exact (undo _ _ _ (residual_null a x) @ (Product.C.preserves e a x)^).
Defined.
Definition attaching_null_from_projective_descent :=
  snd (CayleyDicksonAttachment.cd_attaching_criterion e) agreement_from_projective_descent.
Definition obstruction_null_from_projective_descent :=
  snd (MixedQuaternionicObstruction.MixedQuaternionicObstruction.criterion e)
    agreement_from_projective_descent.
End Comparison.
End CDProjectiveCover.
