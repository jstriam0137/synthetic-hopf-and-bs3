From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require SectorVertexGeometry SectorVertexData PolygonSectorRays.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CalibratedAngularEdges.
Section Equator.
Context `{Funext}{V E D:Type}(l r:E->V)(read:Coeq l r->Join Bool D)(n:Bool)
 (half:AngularSector.AngularSector.sector l r read (joinl n))
 (data:forall v,SectorVertexData.SectorVertexData.at_vertex l r read n half v).
Local Notation ray := IncidenceFans.IncidenceFans.ray.
Local Notation m := (AngularSector.AngularSector.member half).
Local Notation rho := (AngularSector.AngularSector.radius half).
Local Notation inc := (functor_join (fun _:Unit=>n) (idmap:D->D)).
Local Notation point := (@PolygonSectorRays.PolygonSectorRays.point D).
Local Notation allowed := (IncidenceFans.IncidenceFans.member n).
Local Notation spoke := (@IncidenceFans.IncidenceFans.spoke D n).
Local Definition center_choice : Contr (Join Unit D) := _.
Definition chosen : Coeq l r->Join Unit D :=
  @Coeq_rec _ _ l r _ (fun v=>point (data v).1) (fun _=>@path_contr _ center_choice _ _).
Local Definition beta (v:V)(a:m v) := (data v).2.2 a.
Local Definition arg (v:V)(a:m v) : allowed (data v).1 := (beta v a).1.
Local Notation cover := (AngularCapLift.AngularCapLift.cover read (joinl n)).
Definition occurrence (v:V)(a:m v):cover := (coeq v;rho v a).
Local Notation gauge := (SectorVertexGeometry.SectorVertexGeometry.angular_gauge n read chosen).
Local Notation included := (PolygonSectorRays.PolygonSectorRays.included n).
Definition vertex_beta (v:V)(a:m v) :
  gauge (occurrence v a) @ (data v).2.1=included (data v).1 (arg v a).
Proof.
 refine (SectorVertexGeometry.SectorVertexGeometry.at_vertex n read chosen (occurrence v a)
   (data v).1 (arg v a) 1 (data v).2.1 (beta v a).2 @ concat_1p _).
Defined.
Definition original_arc (e:E) : ray (data (l e)).1=ray (data (r e)).1 :=
 ((data (l e)).2.1)^ @ ap read (cglue e) @ (data (r e)).2.1.
Local Definition transfer {A:Type}{p a b c d:A}(u:p=a)(v:p=b)(f:a=c)(g:b=d)(e:a=b)(i:u @ e=v) :
 (u @ f) @ (f^ @ e @ g)=v @ g.
Proof. destruct f,g,e,i. hott_simpl. Defined.
Definition arc_beta (e:E)(a:m(l e))(b:m(r e))(path:point (data (l e)).1=point (data (r e)).1):
 ap inc path @ included (data (r e)).1 (arg _ b) = included (data (l e)).1 (arg _ a) @ original_arc e.
Proof.
 refine (PolygonSectorRays.PolygonSectorRays.edge_beta n (data (l e)).1 (data (r e)).1
  (arg _ a) (arg _ b) (original_arc e) _ path).
 exact (whiskerR (beta _ a).2^ _ @ transfer (rho _ a) (rho _ b) (data _).2.1 (data _).2.1 (ap read (cglue e))
    (AngularSector.AngularSector.commute half e a b) @ (beta _ b).2).
Defined.
End Equator.
End CalibratedAngularEdges.
