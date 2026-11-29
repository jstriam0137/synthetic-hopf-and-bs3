From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Require TriangleHemisphere PolygonSectorRays AngularCapLift.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SectorVertexGeometry.
Section Cone.
Context {D:Type}.
Definition center_path (y:Join Unit D):joinl tt=y.
Proof.
 revert y. snapply Join_ind.
 - intros []; reflexivity.
 - exact (jglue tt).
 - intros [] d. exact (transport_paths_r (jglue tt d) 1 @ concat_1p _).
Defined.
End Cone.
Section Rays.
Context {Q D:Type}(n:Bool)(f:Q->Join Bool D)(chosen:Q->Join Unit D).
Local Notation inc := (functor_join (fun _:Unit=>n) (idmap:D->D)).
Local Notation cover := (AngularCapLift.AngularCapLift.cover f (joinl n)).
Definition angular_gauge (x:cover) : inc (chosen x.1)=f x.1 :=
  (ap inc (center_path (chosen x.1)))^ @ x.2.
Local Definition solve {Y:Type}{a b d x y:Y}(u:a=b)(v:b=d)(e:d=y)(p:a=x)(q:x=y)
 (s:(u @ v) @ e=p @ q): (u^ @ p) @ q=v @ e.
Proof. destruct u,v,e,p. exact s^. Defined.
Definition at_vertex `{Funext} (x:cover)(label:Bool+D)(w:IncidenceFans.IncidenceFans.member n label)
 (node:chosen x.1=PolygonSectorRays.PolygonSectorRays.point label)
 (actual:f x.1=IncidenceFans.IncidenceFans.ray label)
 (radial:x.2 @ actual=IncidenceFans.IncidenceFans.spoke n label w):
 angular_gauge x @ actual = ap inc node @ PolygonSectorRays.PolygonSectorRays.included n label w.
Proof.
 pose (u:=center_path (chosen x.1)).
 apply (solve (ap inc u) (ap inc node)).
 assert (co:Contr (Join Unit D)) by exact _.
 assert (z:u @ node=PolygonSectorRays.PolygonSectorRays.small_radius label) by apply path_ishprop.
 exact (whiskerR ((ap_pp inc u node)^ @ ap (ap inc) z) _ @
   PolygonSectorRays.PolygonSectorRays.aligns n label w @ radial^).
Defined.
Context {A X:Type}(a:A)(chart:X->Join A Q)(cell:X->Join Unit cover)
 (image:functor_join (fun _:Unit=>a) (AngularCapLift.AngularCapLift.map f (joinl n)) o cell==chart).
Definition lift (x:X):Join Unit (Join A D) :=
  (equiv_trijoin_twist Unit A D)^-1 (functor_join (fun _:Unit=>a) (fun z:cover=>chosen z.1) (cell x)).
Definition actual (x:X):Join Bool (Join A D) :=
 (equiv_trijoin_twist Bool A D)^-1 (functor_join idmap f (chart x)).
Definition geometric (x:X):actual x=TriangleHemisphere.TriangleHemisphere.include n (lift x).
Proof.
 pose (k:=AngularCapLift.AngularCapLift.map f (joinl n)). pose (turn:=(equiv_trijoin_twist Bool A D)^-1).
 pose (s:=fun _:Unit=>a). pose (read:=fun z:cover=>chosen z.1).
 refine (ap (turn o functor_join idmap f) (image x)^ @ ap turn ((functor_join_compose s k (idmap:A->A) f (cell x))^ @ _) @ _).
 - refine (functor2_join (fun _=>1) (fun z=>(angular_gauge z)^) _ @ _).
   exact (functor_join_compose s read (idmap:A->A) inc (cell x)).
 - apply TriangleHemisphere.TriangleHemisphere.put.
Defined.
End Rays.
End SectorVertexGeometry.
