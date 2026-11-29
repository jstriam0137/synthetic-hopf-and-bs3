From HoTT Require Import Basics Types Pointed Cubical.PathSquare
  Homotopy.Suspension Homotopy.Join Homotopy.HSpace Homotopy.HSpaceS1 Spaces.Spheres.
From Octonionic Require Import BRDiamondNaturality.
From HoTT.WildCat Require Import Core Equiv Universe.
Require Import ProjectivePlane.
Require CDRelativeSquareMap CDNormalizerPhaseReading CDNormalizerProjectedDiamond
  CDEulerCoordinates CDEulerUniformSquare CDEulerUniformSpecialization CDProjectiveRotations.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDNormalizerWeightedEuler.
Local Notation C:=(psphere@{Set} 1).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation Y:=(Join@{Set Set Set} Bool Q).
Local Notation S:=(Susp@{Set} C).
Local Notation t:=two_point_origin@{Set Set Set _}.
Local Notation mul:=sgop_s1.
Local Notation bar:=HopfStage.complex_conj.

(** Four meridian identifications and the equation for the 2-cell they bound. *)
Definition realizes {X T:Type}{u v:X} (p q r s:u=v)(d:PathSquare p q^ r s^)
  (f:X->T){n h:T}(en:f u = n)(eh:f v = h)
  (p' q' r' s':n=h)(w:PathSquare p' q'^ r' s'^):Type.
Proof.
  destruct en,eh.
  exact {i:ap f p=p' & {j:ap f q=q' & {k:ap f r=r' & {l:ap f s=s' &
    map_oriented_square f i j k l d=w }}}}.
Defined.
Section Display.
Context `{Univalence} {A B:Type@{Set}}(e:A<~>B)(s:Susp A).
Local Notation Q':=(Join@{Set Set Set} Bool B).
Let longitude:Q':=susp_to_join B (functor_susp e s).
Let read':Q'->Susp@{Set} A:=functor_susp e^-1 o join_to_susp B.
Let proj:Join@{Set Set Set} Bool Q' -> Susp@{Set} (Susp@{Set} A):=
  functor_susp read' o join_to_susp Q'.
Definition unweighted:realizes (CDEulerUniformSquare.CDEulerUniformSquare.arc (joinl true:Q')) (CDEulerUniformSquare.CDEulerUniformSquare.arc (joinl false:Q'))
    (CDEulerUniformSquare.CDEulerUniformSquare.arc longitude) (CDEulerUniformSquare.CDEulerUniformSquare.arc (functor_join negb idmap longitude)) (CDEulerUniformSquare.CDEulerUniformSquare.native B longitude)
    proj 1 1 (merid North) (merid South) (merid s) (merid (susp_neg A s)) (CDEulerUniformSquare.CDEulerUniformSquare.longitude A B e s).
Proof.
  let h:=eval cbv beta zeta delta [CDEulerUniformSquare.CDEulerUniformSquare.longitude] in (CDEulerUniformSquare.CDEulerUniformSquare.longitude A B e s) in
  lazymatch h with map_oriented_square _ ?a ?b ?c ?d _ =>
    exact (a;(b;(c;(d;idpath _)))) end.
Defined.
End Display.
Local Definition composed {X Y T:Type}{u v:X}(p q r s:u=v)(d:PathSquare p q^ r s^)
  (f:X->Y)(g:Y->T){p' q' r' s':f u=f v}
  (a:ap f p=p')(b:ap f q=q')(c:ap f r=r')(e:ap f s=s')
  {p'' q'' r'' s'':g(f u)=g(f v)}
  (i:ap g p'=p'')(j:ap g q'=q'')(k:ap g r'=r'')(l:ap g s'=s''):
  realizes p q r s d (g o f) 1 1 p'' q'' r'' s''
    (map_oriented_square g i j k l (map_oriented_square f a b c e d)).
Proof.
  pose (z:=CDRelativeSquareMap.CDRelativeSquareMap.compose f g a b c e i j k l d).
  let t:=type of z in lazymatch t with _ = map_oriented_square _ ?a ?b ?c ?e _ =>
    exact (a;(b;(c;(e;z^)))) end.
Defined.
Local Definition post {X Y T:Type}{u v:X}(p q r s:u=v)(d:PathSquare p q^ r s^)
  (f:X->Y)(g:Y->T){p' q' r' s':f u=f v}(d':PathSquare p' q'^ r' s'^)
  (x:realizes p q r s d f 1 1 p' q' r' s' d')
  {p'' q'' r'' s'':g(f u)=g(f v)}
  (i:ap g p'=p'')(j:ap g q'=q'')(k:ap g r'=r'')(l:ap g s'=s''):
  realizes p q r s d (g o f) 1 1 p'' q'' r'' s'' (map_oriented_square g i j k l d').
Proof.
  destruct x as [a [b [c [e w]]]]. destruct w.
  exact (composed p q r s d f g a b c e i j k l).
Defined.
Definition mark {X T:Type}{u v:X}(f:X->T){n h:T}(en:f u = n)(eh:f v=h)
  (p:u=v)(r:n=h):Type.
Proof. destruct en,eh. exact (ap f p=r). Defined.
Definition extend_mark {X T:Type}{u v:X}(f:X->T){n h:T}(en:f u = n)(eh:f v=h)
  (p:u=v){r s:n=h}(m:mark f en eh p r)(a:r=s):mark f en eh p s.
Proof. destruct en,eh. exact (m @ a). Defined.
Definition paint {X T:Type}{u v:X}(f:X->T){n h:T}(en:f u = n)(eh:f v=h)
 (p q r s:u=v){p' q' r' s':n=h}(a:mark f en eh p p')(b:mark f en eh q q')
 (c:mark f en eh r r')(e:mark f en eh s s')(z:PathSquare p q^ r s^):PathSquare p' q'^ r' s'^.
Proof. destruct en,eh. exact (map_oriented_square f a b c e z). Defined.
Local Definition composed_mark {X Y Z A B:Type}{u v:X}(f:X->Y)(g:Y->Z)
  (k:A->B)(r:A->f u=f v)(t:B->g (f u)=g (f v))(beta:forall l,ap g (r l)=t (k l))
  (p:u=v)(l:A)(e:ap f p=r l)(l':A)(w:l=l'):
  ap_compose f g p @ ap (ap g) (e @ ap r w) @ beta l' =
  (ap_compose f g p @ ap (ap g) e @ beta l) @ ap t (ap k w).
Proof. destruct w. rewrite !concat_p1. reflexivity. Defined.
Section Weighted.
Context `{Univalence}.
Let rd:Y->S:=functor_susp CDEulerCoordinates.CDEulerCoordinates.read o join_to_susp Q.
Let Z (p:C):Y->Y:=functor_join idmap (CDProjectiveRotations.CDProjectiveRotations.rotate t p).
Let k (p:C):C->C:=mul (bar p).
Let output (s:C):CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.framed:=(((North,South),(s,susp_neg (Sphere 0) s)); CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_longitude s).
Let sweep:=ltac:(
  let v:=eval cbv beta iota zeta delta [output pr2 CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_longitude CDEulerUniformSquare.CDEulerUniformSquare.longitude]
    in ((output North).2) in
  lazymatch v with map_oriented_square _ _ _ _ _ (?f ?q) => exact f end).
Let native_edge:forall x:Q,ap rd (CDEulerUniformSquare.CDEulerUniformSquare.arc x)=merid (CDEulerCoordinates.CDEulerCoordinates.read x).
Proof.
  assert (w:forall s:C,forall x:Q,ap rd (CDEulerUniformSquare.CDEulerUniformSquare.arc x)=merid (CDEulerCoordinates.CDEulerCoordinates.read x)).
  { intro s.
    let v:=eval cbv beta iota zeta delta [output pr2 CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_longitude CDEulerUniformSquare.CDEulerUniformSquare.longitude]
      in ((output s).2) in
    lazymatch v with map_oriented_square _ _ _ (?edge @ _) _ (?sw ?q) =>
      let abs:=eval pattern q in edge in
      lazymatch abs with ?fn _=>exact fn end end. }
  exact (w North).
Defined.
Let pinned:=CDRelativeSquareMap.CDRelativeSquareMap.sections (fun _:Y=>S) (joinl true) (joinl false) North South.
Let diagram (f:pinned)(x:Q)(w:CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.framed):Type:=
  realizes (CDEulerUniformSquare.CDEulerUniformSquare.arc (joinl true:Q)) (CDEulerUniformSquare.CDEulerUniformSquare.arc (joinl false:Q)) (CDEulerUniformSquare.CDEulerUniformSquare.arc x)
    (CDEulerUniformSquare.CDEulerUniformSquare.arc (functor_join negb idmap x)) (sweep x) f.1 (fst f.2) (snd f.2)
    (merid (fst (fst w.1))) (merid (snd (fst w.1))) (merid (fst (snd w.1)))
    (merid (snd (snd w.1))) w.2.
Let weighted (p:C):pinned:=(rd o Z p;(1,1)).
Let rotated (p:C):pinned:=(functor_susp (k p) o rd;(1,1)).
Let read_weight (p:C):weighted p=rotated p.
Proof.
  apply (CDRelativeSquareMap.CDRelativeSquareMap.fixed_path (weighted p) (rotated p)
    (CDEulerCoordinates.CDEulerCoordinates.read2_nat (CDProjectiveRotations.CDProjectiveRotations.rotate t p) (k p) (CDEulerCoordinates.CDEulerCoordinates.rotation_coordinate p)));
    reflexivity.
Defined.
Let input (s:C):Q:=susp_to_join Bool (functor_susp S0_to_Bool s).
Local Opaque CDEulerUniformSquare.CDEulerUniformSquare.native realizes map_oriented_square.
Let at_input (p s:C):diagram (rotated p) (input s) (CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.send (k p) (output s)).
Proof.
  let goaltype:=lazymatch goal with |- ?x=>let v:=eval cbv beta iota zeta delta
    [diagram rotated CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.send output fst snd pr1 pr2] in x in constr:(v) end in
  lazymatch goaltype with realizes ?p0 ?p1 ?p2 ?p3 ?z ?f _ _ _ _ _ _
    (map_oriented_square ?su ?i ?j ?k0 ?l ?v) =>
      let core:=eval cbv beta zeta delta [CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_longitude CDEulerUniformSquare.CDEulerUniformSquare.longitude] in v in
      lazymatch core with map_oriented_square ?rd' ?a ?b ?c ?e ?nat =>
        exact (composed p0 p1 p2 p3 nat rd' su a b c e i j k0 l)
      end
    end.
Defined.
Let input_read (s:C):CDEulerCoordinates.CDEulerCoordinates.read (input s)=s:=CDEulerUniformSquare.CDEulerUniformSquare.input_read (Sphere 0) Bool equiv_S0_Bool s.
Let read_equiv:IsEquiv CDEulerCoordinates.CDEulerCoordinates.read:=equiv_isequiv
  (emap Susp equiv_S0_Bool^-1 oE equiv_join_susp Bool).
Definition at_meridian (p:C)(x:Q)(s:C)(h:CDEulerCoordinates.CDEulerCoordinates.read x=s):
  diagram (weighted p) x (CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.send (k p) (output s)).
Proof.
  refine (transport (fun f=>diagram f x _) (read_weight p)^ _).
  exact (transport (fun w:hfiber CDEulerCoordinates.CDEulerCoordinates.read s=>diagram (rotated p) w.1 _)
    (@path_contr _ (contr_map_isequiv (Build_Equiv _ _ CDEulerCoordinates.CDEulerCoordinates.read read_equiv) s)
      (input s;input_read s) (x;h)) (at_input p s)).
Defined.
Let ratio:=CDNormalizerPhaseReading.CDNormalizerPhaseReading.P.angle C C mul (fun u=>isequiv_hspace_right_op u).
Definition weighted_transverse (a b c d:C):
  diagram (weighted (CDNormalizerPhaseReading.CDNormalizerPhaseReading.outer a b))
    (CDProjectiveRotations.CDProjectiveRotations.rotate t (CDNormalizerPhaseReading.CDNormalizerPhaseReading.inner a b) (input (ratio c d)))
    (CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.send (k (CDNormalizerPhaseReading.CDNormalizerPhaseReading.outer a b)) (output (mul (bar (CDNormalizerPhaseReading.CDNormalizerPhaseReading.inner a b)) (ratio c d)))) :=
  at_meridian (CDNormalizerPhaseReading.CDNormalizerPhaseReading.outer a b) _ _ (CDEulerCoordinates.CDEulerCoordinates.rotation_coordinate (CDNormalizerPhaseReading.CDNormalizerPhaseReading.inner a b) _ @
    ap (k (CDNormalizerPhaseReading.CDNormalizerPhaseReading.inner a b)) (input_read (ratio c d))).
Let marker (f:pinned)(p:C):=forall x:Q, mark f.1 (fst f.2) (snd f.2)
  (CDEulerUniformSquare.CDEulerUniformSquare.arc x) (merid (k p (CDEulerCoordinates.CDEulerCoordinates.read x))).
Let arc_family (f:pinned)(p:C)(A:marker f p)(x:Q)(s:C)(h:CDEulerCoordinates.CDEulerCoordinates.read x=s)
  (j:CDEulerCoordinates.CDEulerCoordinates.read (functor_join negb idmap x)=susp_neg (Sphere 0) s):=
  paint f.1 (fst f.2) (snd f.2) (CDEulerUniformSquare.CDEulerUniformSquare.arc (joinl true:Q)) (CDEulerUniformSquare.CDEulerUniformSquare.arc (joinl false:Q))
    (CDEulerUniformSquare.CDEulerUniformSquare.arc x) (CDEulerUniformSquare.CDEulerUniformSquare.arc (functor_join negb idmap x))
    (A (joinl true)) (A (joinl false))
    (extend_mark f.1 (fst f.2) (snd f.2) _ (A x) (ap merid (ap (k p) h)))
    (extend_mark f.1 (fst f.2) (snd f.2) _ (A _) (ap merid (ap (k p) j)))
    (sweep x).
Let reflected (x:Q):CDEulerCoordinates.CDEulerCoordinates.read (functor_join negb idmap x)=susp_neg (Sphere 0) (CDEulerCoordinates.CDEulerCoordinates.read x):=
  CDEulerUniformSquare.CDEulerUniformSquare.reflected (Sphere 0) Bool equiv_S0_Bool x.
Let law (f:pinned)(p:C)(A:marker f p):=forall (x:Q)(s:C)(h:CDEulerCoordinates.CDEulerCoordinates.read x=s),
  arc_family f p A x s h (reflected x @ ap (susp_neg (Sphere 0)) h)=(CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.send (k p) (output s)).2.
Let rawmark (p:C):marker (rotated p) p := fun x=>
  ap_compose rd (functor_susp (k p)) (CDEulerUniformSquare.CDEulerUniformSquare.arc x) @ ap (ap (functor_susp (k p))) (native_edge x) @
    functor_susp_beta_merid (k p) (CDEulerCoordinates.CDEulerCoordinates.read x).
Let input_law (p s:C):arc_family (rotated p) p (rawmark p) (input s) s (input_read s)
    (reflected _ @ ap (susp_neg (Sphere 0)) (input_read s))=(CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.send (k p) (output s)).2.
Proof.
  let v:=eval cbv beta iota zeta delta [output pr2 CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_longitude CDEulerUniformSquare.CDEulerUniformSquare.longitude]
    in ((output s).2) in
  lazymatch v with map_oriented_square ?f ?a ?b (?c @ ap merid ?h) (?e @ ap merid ?j) ?nat =>
    let g:=constr:(functor_susp (k p)) in
    pose (z:=CDRelativeSquareMap.CDRelativeSquareMap.compose f g a b (c @ ap merid h) (e @ ap merid j)
      (functor_susp_beta_merid (k p) North) (functor_susp_beta_merid (k p) South)
      (functor_susp_beta_merid (k p) s) (functor_susp_beta_merid (k p) (susp_neg (Sphere 0) s)) nat);
    refine (_ @ z^);
    exact (ap011 (fun uu vv=>map_oriented_square (g o f) (rawmark p (joinl true)) (rawmark p (joinl false)) uu vv nat)
      (@composed_mark _ _ _ _ _ (joinl true:Y) (joinl false:Y) f g (k p) merid merid
        (functor_susp_beta_merid (k p)) _ _ c _ h)^
      (@composed_mark _ _ _ _ _ (joinl true:Y) (joinl false:Y) f g (k p) merid merid
        (functor_susp_beta_merid (k p)) _ _ e _ j)^)
  end.
Defined.
Definition meridian_chart (p:C):{A:marker (weighted p) p & law (weighted p) p A}.
Proof.
  refine (transport (fun f=>{A:marker f p & law f p A}) (read_weight p)^ _).
  exists (rawmark p). intros x s h.
  exact (transport (fun w:hfiber CDEulerCoordinates.CDEulerCoordinates.read s=>arc_family (rotated p) p (rawmark p) w.1 s w.2
      (reflected _ @ ap (susp_neg (Sphere 0)) w.2)=(CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.send (k p) (output s)).2)
    (@path_contr _ (contr_map_isequiv (Build_Equiv _ _ CDEulerCoordinates.CDEulerCoordinates.read read_equiv) s)
      (input s;input_read s) (x;h)) (input_law p s)).
Defined.
Definition axial:=weighted.
Definition markings:=marker.
Definition geometry:=law.
End Weighted.
End CDNormalizerWeightedEuler.
