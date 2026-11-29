(** At either pole the only remaining condition identifies the two
    composites around the normalized square.  The cap on the local
    disk is then forced by contractibility. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Suspension Spaces.Spheres.
From Octonionic Require Import BRDiamondNaturality.
Require CDNormalizerCircleCapImage CDNormalizerCarrierImage CDNormalizerPoleCapTransport.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerConeCapCriterion.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation L:=(Join@{Set Set Set} Q Unit).
Local Notation A:=(Sphere@{Set} 0).
Local Notation T:=(Susp@{Set} Unit).
Local Notation core:=(@joinl Q Unit).
Local Notation plane:=(CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.P.plane Bool Bool Bool).
Section Edges.
Context {X Y:Type}(f:X->Y){x y z:X}(p:x=y)(q:z=y)
  {p1 q1}{a a':ap f p=p1}{b b':ap f q=q1}(u:a=a')(v:b=b').
Definition vertical_change (t:PathSquare p q^ p q^):=
  ap011 (fun l r=>map_oriented_square f l r l r t) u v.
Definition vertical_cap:vertical_change (sq_path 1) @ map_vertical_cap f a' b'=map_vertical_cap f a b.
Proof. unfold vertical_change. destruct u,v. apply concat_1p. Defined.
End Edges.
Section OtherEdges.
Context {X Y:Type}(f:X->Y){x y z:X}(p:x=y)(q:x=z)
  {p1 q1}{a a':ap f p=p1}{b b':ap f q=q1}(u:a=a')(v:b=b').
Definition horizontal_change (t:PathSquare p q^ q p^):=
  ap011 (fun l r=>map_oriented_square f l r r l t) u v.
Definition horizontal_cap:horizontal_change (sq_path (concat_pV _ @ (concat_pV _)^))
  @ map_horizontal_cap f a' b'=map_horizontal_cap f a b.
Proof. unfold horizontal_change. destruct u,v. apply concat_1p. Defined.
End OtherEdges.
Section AtPole.
Universe j. Constraint Set < j.
Local Notation da:=CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.disk_axis@{j}.
Local Notation sa:=CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.sphere_axis@{j}.
Local Notation emb:=CDNormalizerCarrierImage.CDNormalizerCarrierImage.e@{j j Set}.
Local Notation mk:=CDNormalizerCarrierImage.CDNormalizerCarrierImage.mk@{j j Set Set Set}.
Local Notation cir:=CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.circle@{j j}.
Local Notation dN:=CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.disk_north@{j j j Set Set Set Set Set Set Set Set Set Set Set Set Set Set}.
Local Notation dS:=CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.disk_south@{j j j Set Set Set Set Set Set Set Set Set Set Set Set Set Set}.
Local Notation direct:=CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.sphere_read@{j j j Set Set}.
Local Notation image:=CDNormalizerCarrierImage.CDNormalizerCarrierImage.image@{j Set Set Set Set Set Set Set Set Set j Set Set Set Set Set Set Set Set Set Set Set Set Set j Set j Set}.
Local Notation on_cone:=CDNormalizerCarrierImage.CDNormalizerCarrierImage.on_cone@{j Set Set Set Set Set Set Set Set Set j}.
Local Notation capN:=CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.common_north@{j j j Set Set Set Set Set Set Set j Set j Set}.
Local Notation capS:=CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.common_south@{j j j Set Set Set Set Set Set Set j Set j Set}.
Local Notation circleN:=CDCarrierEquatorialCaps.CDCarrierEquatorialCaps.at_north@{j j Set Set Set Set Set j Set j Set}.
Local Notation circleS:=CDCarrierEquatorialCaps.CDCarrierEquatorialCaps.at_south@{j j Set Set Set Set Set j Set j Set}.
Local Notation chain:=CDNormalizerOuterColumns.CDNormalizerOuterColumns.chain.
Local Notation compose:=CDRelativeSquareMap.CDRelativeSquareMap.compose.
Local Notation computes:=CDNormalizerPoleCapTransport.CDNormalizerPoleCapTransport.computes.
Local Instance closed:Contr L:=contr_equiv (Join Unit Q) (equiv_join_sym Unit Q).

Context `{Univalence}(h:functor_join@{Set Set Set Set Set Set j} negb negb==idmap)
  (hh:forall i,h(joinl i)=zigzag (negb i) i i)(k:A).
Let a:=da true false true. Let b:=da true false false.
Let a':=sa true false true. Let b':=sa true false false.
Let c:=mk k North. Let d:=mk k South.
Context (alpha:chain core (emb k) a c=a')(beta:chain core (emb k) b d=b').
Let F:=map_oriented_square core a b a b. Let G:=map_oriented_square (emb k) c d c d.
Let F':=map_oriented_square core a b b a. Let G':=map_oriented_square (emb k) c d d c.
Let u:=zigzag true false true. Let v:=zigzag true false false.
Definition north_change t:=compose core (emb k) a b a b c d c d t @ vertical_change plane u v alpha beta t.
Definition south_change t:=compose core (emb k) a b b a c d d c t @ horizontal_change plane u v alpha beta t.
Definition north_cube:=
  ap G (dN h hh) @ image h hh k North=north_change (cir h hh true) @ direct h hh true.
Definition south_cube:=
  ap G' (dS h hh) @ image h hh k South=south_change (cir h hh false) @ direct h hh false.
Definition north (w:north_cube):
  (image h hh k North)^ @ fst (on_cone h hh k).2=capN h hh.
Proof.
  refine (computes F G (map_oriented_square plane a' b' a' b') north_change
    (map_vertical_cap core a b) (map_vertical_cap (emb k) c d) (map_vertical_cap plane a' b') _
    (circleN h hh) (dN h hh) (direct h hh true) (image h hh k North) w _ _).
  - unfold north_change. refine (concat_pp_p _ _ _ @ whiskerL _ (vertical_cap plane u v alpha beta) @ _).
    exact (CDRelativeSquareMap.CDRelativeSquareMap.compose_vertical core (emb k) a b c d).
  - apply path_contr.
Defined.
Definition south (w:south_cube):
  (image h hh k South)^ @ snd (on_cone h hh k).2=capS h hh.
Proof.
  refine (computes F' G' (map_oriented_square plane a' b' b' a') south_change
    (map_horizontal_cap core a b) (map_horizontal_cap (emb k) c d) (map_horizontal_cap plane a' b') _
    (circleS h hh) (dS h hh) (direct h hh false) (image h hh k South) w _ _).
  - unfold south_change. refine (concat_pp_p _ _ _ @ whiskerL _ (horizontal_cap plane u v alpha beta) @ _).
    exact (CDRelativeSquareMap.CDRelativeSquareMap.compose_horizontal core (emb k) a b c d).
  - apply path_contr.
Defined.
End AtPole.
End CDNormalizerConeCapCriterion.
