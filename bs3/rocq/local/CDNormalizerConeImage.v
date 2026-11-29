Require CDCanonicalPanel CDRelativeSquareMap.
From HoTT Require Import Basics Types Pointed Cubical.PathSquare Homotopy.Suspension Homotopy.Join Spaces.Spheres.
From Octonionic Require Import BRDiamondNaturality.
Require CDNormalizerConeReader CDNormalizerConeFilling CDNormalizerDiskPanel.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerConeImage.
Local Notation I:=(Susp@{Set} Unit).
Local Notation A:=(Sphere@{Set} 0).
Local Notation L:=(Susp@{Set} A).
Local Notation S:=(Susp@{Set} L).
Local Notation rev:=(susp_neg Unit).

Section Normalize.
Context `{Univalence}(k:A).
Let ch:I->L:=chamber_inclusion k.
Let f:=functor_susp ch.
Let e (i:I):ap f (merid i)=merid (ch i):=functor_susp_beta_merid ch i.
Let neg (i:I):ch (rev i)=susp_neg A (ch i):=(susp_neg_natural (fun _:Unit=>k) i)^.
Definition normalize (z:CDNormalizerConeReader.CDNormalizerConeReader.panels (fun i=>merid (ch i))):
  @CDCanonicalPanel.CDCanonicalPanel.relative I (fun i=>CDCanonicalPanel.CDCanonicalPanel.square (ch i)) North South CDCanonicalPanel.CDCanonicalPanel.north CDCanonicalPanel.CDCanonicalPanel.south:=
  (fun i=>CDNormalizerDiskPanel.CDNormalizerDiskPanel.reb (@merid L) 1 1 1 (1 @ neg i) (z.1 i);
    (CDNormalizerDiskPanel.CDNormalizerDiskPanel.nv (@merid L) (fst z.2) 1 1 (1 @ neg North) 1,
     CDNormalizerDiskPanel.CDNormalizerDiskPanel.nh (@merid L) (snd z.2) 1 1 1 (1 @ neg South) 1 1)).
Local Definition remarked (d:CDCanonicalPanel.CDCanonicalPanel.disk):CDCanonicalPanel.CDCanonicalPanel.disk:=
  (fun i=>CDNormalizerDiskPanel.CDNormalizerDiskPanel.reb (@merid I) 1 1 1 1 (d.1 i);
    (CDNormalizerDiskPanel.CDNormalizerDiskPanel.nv (@merid I) (fst d.2) 1 1 1 1,
     CDNormalizerDiskPanel.CDNormalizerDiskPanel.nh (@merid I) (snd d.2) 1 1 1 1 1 1)).
Definition sends (d:CDCanonicalPanel.CDCanonicalPanel.disk):
  CDCanonicalPanel.CDCanonicalPanel.send_panel k (remarked d)=normalize (CDNormalizerConeReader.CDNormalizerConeReader.map_panel f (@merid I) (fun i=>merid (ch i)) e d).
Proof.
  lazymatch goal with |- ?v = ?w=>apply (CDRelativeSquareMap.CDRelativeSquareMap.fixed_path v w (fun i=>
    CDNormalizerDiskPanel.CDNormalizerDiskPanel.push f ch (@merid I) (@merid L) e 1 1 1 1 (neg i) (d.1 i))) end.
  - exact (CDNormalizerDiskPanel.CDNormalizerDiskPanel.push_v f ch (@merid I) (@merid L) e 1 1 1 1 (d.1 North) (fst d.2) 1).
  - exact (CDNormalizerDiskPanel.CDNormalizerDiskPanel.push_h f ch (@merid I) (@merid L) e 1 1 1 1 1 1 (d.1 South) (snd d.2) 1 1).
Defined.
End Normalize.
Section Read.
Context {X Y Z:Type}{n s:X}(r:I->n=s)(g:Y->Z).
Definition post {y z:Y}(t:I->y=z)(v:I->g y=g z)(b:forall i,ap g (t i)=v i)
  (h:CDNormalizerConeReader.CDNormalizerConeReader.charts r ((y,z);t)):CDNormalizerConeReader.CDNormalizerConeReader.charts r ((g y,g z);v).
Proof.
  destruct h as [[f [en es]] a]. cbn [fst snd pr1 pr2] in *. destruct en,es.
  exact ((g o f;(1,1));fun i=>ap_compose f g (r i) @ ap (ap g) (a i) @ b i).
Defined.
Definition post_action `{Funext} {y z:Y}(t:I->y=z)(v:I->g y=g z)(b:forall i,ap g (t i)=v i)
  (h:CDNormalizerConeReader.CDNormalizerConeReader.charts r ((y,z);t))(d:CDNormalizerConeReader.CDNormalizerConeReader.panels r):
  CDNormalizerConeReader.CDNormalizerConeReader.map_panel g t v b (CDNormalizerConeReader.CDNormalizerConeReader.action r _ h d)=CDNormalizerConeReader.CDNormalizerConeReader.action r _ (post t v b h) d.
Proof.
  destruct h as [[f [en es]] a]. cbn [fst snd pr1 pr2] in *. destruct en,es.
  exact (CDNormalizerConeReader.CDNormalizerConeReader.compose f g r t v a b d).
Defined.
End Read.
Section Image.
Context `{Univalence} {X:Type} `{Contr X} {n s:X}(r:I->n=s)(k:A).
Let ch:I->L:=chamber_inclusion k.
Let f:=functor_susp ch.
Let info:=((@North L,@South L);fun i:I=>merid (ch i)):
  {v:S*S & I->fst v=snd v}.
Let e (i:I):ap f (merid i)=merid (ch i):=functor_susp_beta_merid ch i.
Let unit_chart:=CDNormalizerConeReader.CDNormalizerConeReader.chosen r ((@North I,@South I);@merid I).
Definition disk_image (h:CDNormalizerConeReader.CDNormalizerConeReader.charts r info)(d:CDNormalizerConeReader.CDNormalizerConeReader.panels r):
  normalize k (CDNormalizerConeReader.CDNormalizerConeReader.action r info h d)=CDCanonicalPanel.CDCanonicalPanel.send_panel k (center CDCanonicalPanel.CDCanonicalPanel.disk).
Proof.
  pose (v:=post r f (@merid I) (fun i=>merid(ch i)) e unit_chart).
  refine (ap (normalize k) (CDNormalizerConeReader.CDNormalizerConeReader.same r info h v d) @ _).
  refine (ap (normalize k) (post_action r f (@merid I) (fun i=>merid(ch i)) e unit_chart d)^ @ _).
  refine ((sends k (CDNormalizerConeReader.CDNormalizerConeReader.action r _ unit_chart d))^ @ _).
  apply (ap (CDCanonicalPanel.CDCanonicalPanel.send_panel k)), path_contr.
Defined.
End Image.
End CDNormalizerConeImage.
