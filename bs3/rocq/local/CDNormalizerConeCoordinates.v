Require CDEulerCoordinates CDEulerHopfInput.
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Suspension Spaces.Spheres.
From HoTT.WildCat Require Import Core Universe Equiv.
From Octonionic Require Import BRDiamondNaturality.
Require CDNormalizerConeHopfReader CDEulerUniformSpecialization.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerConeCoordinates.
Import CDNormalizerConeHopfReader.CDNormalizerConeHopfReader.
Local Notation U:=CDEulerUniformSquare.CDEulerUniformSquare.native.
Local Notation A:=(Sphere@{Set} 0).
Local Notation C:=(Sphere@{Set} 1).
Local Notation T:=(Susp@{Set} Unit).
Local Notation J:=Join@{Set Set Set}.
Local Notation Z:=(J Bool Bool).
Local Notation rev:=(susp_neg Unit).
Definition mirror {B:Type@{Set}}:J Bool B->J Bool B:=functor_join negb idmap.
Local Instance inner:Contr (J Bool Unit):=contr_equiv (J Unit Bool) (equiv_join_sym Unit Bool).
Definition unit_reflection (i:T):mirror (susp_to_join Unit i)=susp_to_join Unit (rev i).
Proof. revert i. snapply Susp_ind; [exact 1|exact 1|intros []; apply path_ishprop]. Defined.
Definition mirror_index (k:A)(i:T):mirror (value k i)=value k (rev i):=
  ((functor_join_compose idmap (fun _:Unit=>S0_to_Bool k) negb idmap (susp_to_join Unit i))^ @
    functor_join_compose negb idmap idmap (fun _:Unit=>S0_to_Bool k) (susp_to_join Unit i))
  @ ap (index k) (unit_reflection i).
Definition north_index (k:A):mirror_index k North=1:=1.
Definition south_index (k:A):mirror_index k South=1:=1.
Definition native_type:=forall q:Z,
  PathSquare (CDEulerHopfInput.CDEulerHopfInput.arc (joinl true)) (CDEulerHopfInput.CDEulerHopfInput.arc (joinl false))^ (CDEulerHopfInput.CDEulerHopfInput.arc q) (CDEulerHopfInput.CDEulerHopfInput.arc (mirror q))^.
Definition raw_cell (d:native_type)(k:A)(i:T):=
  sq_GGGG 1 1 1 (ap (fun q=>(CDEulerHopfInput.CDEulerHopfInput.arc q)^) (mirror_index k i)) (d (value k i)).
Local Notation reflected:=(CDEulerUniformSquare.CDEulerUniformSquare.reflected A Bool equiv_S0_Bool).
Definition phase `{Univalence} (k:A)(i:T):
  (ap CDEulerCoordinates.CDEulerCoordinates.read (mirror_index k i) @ index_longitude k (rev i)) @
     (1 @ (susp_neg_natural (fun _:Unit=>k) i)^)=
     reflected (value k i) @ ap (susp_neg A) (index_longitude k i).
Proof. revert i. snapply Susp_ind; [exact 1|exact 1|intros []; apply path_ishprop]. Defined.
Section Adjust.
Context {B V X Y:Type}(g:X->Y){n s:X}(p:B->n=s)(m:V->g n=g s)(v:B->V)
  (e:forall b,ap g (p b)=m (v b)).
Definition last {a b c d d':B}{a' b' c' d0 d1:V}
  (a0:ap g (p a)=m a')(b0:ap g (p b)=m b')(c0:ap g (p c)=m c')
  (w:d=d')(h:v d'=d0)(j:d0=d1)(t:v d=d1)
  (f:(ap v w @ h) @ j=t)(z:PathSquare (p a) (p b)^ (p c) (p d)^):
  sq_GGGG 1 1 1 (ap (fun x=>(m x)^) j)
    (map_oriented_square g a0 b0 c0 (e d' @ ap m h)
      (sq_GGGG 1 1 1 (ap (fun x=>(p x)^) w) z))=
  map_oriented_square g a0 b0 c0 (e d @ ap m t) z.
Proof. destruct w,h,j. cbn [ap concat] in f. destruct f. reflexivity. Defined.
End Adjust.
Local Notation beta:=(CDEulerHopfInput.CDEulerHopfInput.arc_read).
Definition edge (k:A)(i:T):ap CDEulerHopfInput.CDEulerHopfInput.read (CDEulerHopfInput.CDEulerHopfInput.arc (value k i))=merid (chamber_inclusion k i):=
  beta _ @ ap merid (index_longitude k i).
Definition at_longitude (d:native_type)(s:C)(q:Z)(h:CDEulerCoordinates.CDEulerCoordinates.read q=s):=
  map_oriented_square CDEulerHopfInput.CDEulerHopfInput.read (beta (joinl true)) (beta (joinl false))
    (beta q @ ap merid h) (beta (mirror q) @ ap merid (reflected q @ ap (susp_neg A) h)) (d q).
Definition reads `{Univalence} (d:native_type)(k:A)(i:T):
  CDNormalizerDiskPanel.CDNormalizerDiskPanel.reb (@merid C) 1 1 1
    (1 @ (susp_neg_natural (fun _:Unit=>k) i)^)
    (map_oriented_square CDEulerHopfInput.CDEulerHopfInput.read (edge k North) (edge k South) (edge k i) (edge k (rev i))
      (raw_cell d k i))=at_longitude d (chamber_inclusion k i) (value k i) (index_longitude k i).
Proof.
  unfold raw_cell,at_longitude,CDNormalizerDiskPanel.CDNormalizerDiskPanel.reb.
  assert (north:edge k North=beta (joinl true)) by exact (concat_p1 _).
  assert (south:edge k South=beta (joinl false)) by exact (concat_p1 _).
  rewrite north,south. exact (last CDEulerHopfInput.CDEulerHopfInput.read CDEulerHopfInput.CDEulerHopfInput.arc (@merid C) CDEulerCoordinates.CDEulerCoordinates.read beta
    (beta (joinl true)) (beta (joinl false)) (edge k i)
    (mirror_index k i) (index_longitude k (rev i)) _ _ (phase k i) (d (value k i))).
Defined.
Definition read_north `{Univalence} (d:native_type)(k:A):reads d k North=reads d North North:=1.
Definition read_south `{Univalence} (d:native_type)(k:A):reads d k South=reads d North South:=1.
Section Actual.
Context `{Univalence}.
Let input (s:C):=CDEulerHopfInput.CDEulerHopfInput.longitude s.
Local Instance iso:IsEquiv CDEulerCoordinates.CDEulerCoordinates.read:=equiv_isequiv (emap Susp equiv_S0_Bool^-1 oE equiv_join_susp Bool).
Definition selected (s:C)(q:Z)(h:CDEulerCoordinates.CDEulerCoordinates.read q=s):
  at_longitude (U Bool) s q h=CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_longitude s.
Proof.
  pose (w:=(input s;CDEulerUniformSquare.CDEulerUniformSquare.input_read A Bool equiv_S0_Bool s):
    hfiber CDEulerCoordinates.CDEulerCoordinates.read s).
  refine (ap (fun v:hfiber CDEulerCoordinates.CDEulerCoordinates.read s=>at_longitude (U Bool) s v.1 v.2)
    (@path_contr _ (contr_map_isequiv (Build_Equiv _ _ CDEulerCoordinates.CDEulerCoordinates.read iso) s) (q;h) w) @ _).
  reflexivity.
Defined.
Definition actual (k:A)(i:T):=reads (U Bool) k i @
  selected (chamber_inclusion k i) (value k i) (index_longitude k i).
Definition actual_north (k:A):actual k North=actual North North:=1.
Definition actual_south (k:A):actual k South=actual North South:=1.
End Actual.
End CDNormalizerConeCoordinates.
