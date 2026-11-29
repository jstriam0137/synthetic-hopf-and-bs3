From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join Suspension HSpace.
From HoTT.Spaces Require Import Spheres Circle.
Require Import ProjectivePlane.
Require PlaneMonodromy PlaneCofiber CDProjectiveCover.
Require OrbitTorusReading HopfStage TorusHopfCoordinates.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDProjectiveDescent.
Section Descent.
Context `{Univalence}.
Local Notation O2:=two_point_origin.
Local Notation U:=PlaneCofiber.U.
Local Notation J:=PlaneCofiber.J.
Local Notation L:=PlaneCofiber.line.
Local Notation Q:=(J O2).
Local Notation M:=(sig U).
Local Notation north:=(O2;true : U O2).
Local Notation south:=(O2;false : U O2).
Let V (v:M):=J v.1.
Let ch:north=south:>M:=@path_contr _ PlaneCofiber.marked_contr _ _.
Let moved (q:Q):transport V ch q=q.
Proof.
  refine (transport_compose idmap V ch q @ _).
  apply (fun p:ap V ch=1=>transport2 idmap p q).
  exact (ap_compose (fun v:M=>U v.1) (fun T:Type=>Join T T) ch @
      PlaneMonodromy.square_action (ap (fun v:M=>U v.1) ch)).
Defined.
Let switch (q:Q): @paths (sig V) (north;q) (south;q) :=
  path_sigma V (north;q) (south;q) ch (moved q).
Let forget (z:sig V):L := (z.1.1;z.2).
Definition equator_turn (q:Q): (O2;q)=(O2;q) :> L := ap forget (switch q).

Context {R:Type} (h:Join Bool Q->R) (G:L->R)
  (on_equator:forall q:Q,h(joinr q)=G(O2;q)).
Let cap (q:Q):h(joinl true)=G(O2;q):=ap h (jglue true q) @ on_equator q.
Let other (q:Q):h(joinl false)=G(O2;q):=ap h (jglue false q) @ on_equator q.

Context (poles:h(joinl true)=h(joinl false))
  (seam:forall q:Q,cap q @ ap G (equator_turn q)=poles @ other q).

Let P (m:M):=forall q:V m,h(joinl true)=G(m.1;q).
Let radial (m:M):P m:=
  transport P (@path_contr _ PlaneCofiber.marked_contr north m) cap.
Local Definition radial_north (q:Q):radial north q=cap q.
Proof.
  assert (u:@path_contr _ PlaneCofiber.marked_contr north north=1)
   by apply (@path_contr _ (@contr_paths_contr _ PlaneCofiber.marked_contr _ _)).
  unfold radial. rewrite u. reflexivity.
Defined.
Local Definition radial_south (q:Q):radial south q=poles @ other q.
Proof.
  assert (nat:ap (fun _:sig V=>h(joinl true)) (switch q) @ radial south q =
    radial north q @ ap (G o forget) (switch q))
    by exact (concat_Ap (fun w:sig V=> radial w.1 w.2) (switch q)).
  rewrite ap_const,concat_1p,ap_compose,radial_north in nat.
  exact (nat @ seam q).
Defined.
Let raw (t:two_point_sets):Join (U t) (J t)->R :=
  Join_rec (fun _=>h(joinl true)) (fun q=>G(t;q)) (fun i q=>radial (t;i) q).
Definition extension (z:real_projective_plane):R:=
  raw z.1 (equiv_join_powers (U z.1) 2 z.2).
Definition read_sphere : raw O2 == h.
Proof.
  snapply Join_ind_FlFr.
  - intros [|]; [exact 1 | exact poles].
  - intro q. exact (on_equator q)^.
  - intros [|] q; unfold raw; rewrite Join_rec_beta_jglue.
    + rewrite radial_north,concat_1p. unfold cap.
      apply concat_pp_V.
    + rewrite radial_south. unfold other.
      exact (concat_pp_p _ _ _ @ whiskerL poles (concat_pp_V _ _)).
Defined.
Definition on_cover (s:psphere 2):
  extension (CDProjectiveCover.CDProjectiveCover.double_cover s)=
    h(equiv_join_powers Bool 2 (ProjectivePlane.sphere_to_plane_fiber s)) :=
  read_sphere _.
End Descent.

Module O := OrbitTorusReading.OrbitTorusReading.
Module P := CDProjectiveCover.CDProjectiveCover.
Section ProjectedMultiplication.
Context `{Univalence}.
Local Notation C:= (psphere@{Set} 3).
Local Notation S:= (psphere@{Set} 2).
Local Notation mu:= (@hspace_op C HopfStage.sphere3_hspace).
Local Definition descend {I:Type}(F:I->Type)(i:I)(surf:sig F <~> S)
  (coords:C->F i) (proj:C->S)(m:C->C->C)
  (op:C->forall j:I,F j->F j) (cal:forall x,surf(i;coords x)=proj x)
  (beta:forall a x,op a i (coords x)=coords(m a x)) :
  {T:C->S->S & forall a x,T a (proj x)=proj(m a x)}.
Proof.
  pose (lift:=fun (a:C)(z:sig F)=>(z.1;op a z.1 z.2):sig F).
  exists (fun a s=>surf(lift a (surf^-1 s))). intros a x.
  refine (ap (surf o lift a) (ap (fun s:S=>surf^-1 s) (cal x)^ @ eissect surf _) @ _).
  exact (ap (fun j:F i=>surf (i;j)) (beta a x) @ cal (m a x)).
Defined.
Local Opaque O.surface O.S.eta O.A.left_action O.A.coordinate TorusHopfCoordinates.phase_coordinate
  HopfStage.sphere3_hspace.
Definition sphere_action_package :
  {T:C->S->S & forall a x,T a (O.S.eta x)=O.S.eta (mu a x)}.
Proof.
  refine (descend _ _ _ _ _ _ _ O.projection_at _).
  exact (O.A.action_at _).
Defined.
Definition sphere_action:=sphere_action_package.1.
Definition sphere_action_beta:=sphere_action_package.2.
Local Notation Q:=(PlaneCofiber.J two_point_origin).
Let chart : S <~> Join Bool Q := equiv_join_powers Bool 2 oE ProjectivePlane.sphere_to_plane_fiber.
Definition projected_action (a:C)(w:Join Bool Q):real_projective_plane :=
  P.double_cover (sphere_action a (chart^-1 w)).

Context (G:C->PlaneCofiber.line->real_projective_plane)
  (equator:forall a q,projected_action a (joinr q)=G a (two_point_origin;q))
  (poles:forall a, projected_action a (joinl true)=projected_action a (joinl false))
  (seam:forall a q,
      (ap (projected_action a) (jglue true q) @ equator a q) @ ap (G a) (equator_turn q)
      =poles a @ (ap (projected_action a) (jglue false q) @ equator a q)).

Definition projected_product (a:C):real_projective_plane->real_projective_plane :=
  extension (projected_action a) (G a) (equator a).
Definition projected_product_beta (a x:C):
  projected_product a (P.double_cover (O.S.eta x))=P.double_cover (O.S.eta (mu a x)).
Proof.
  refine (on_cover (projected_action a) (G a) (equator a) (poles a) (seam a) _ @ _).
  refine (ap (fun s=>P.double_cover (sphere_action a s)) (eissect chart (O.S.eta x)) @ _).
  exact (ap P.double_cover (sphere_action_beta a x)).
Defined.
End ProjectedMultiplication.
End CDProjectiveDescent.
