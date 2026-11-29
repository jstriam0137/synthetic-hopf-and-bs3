From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces.BAut Require Import Bool.
Require Import UniversalAxis PolygonPolarChart PolygonSemicircles ProjectivePlane.
Require MarkedTourNormalization NormalizedMarkedRays.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module NormalizedTourRays.
Module M:=MarkedTourNormalization.MarkedTourNormalization.
Module P:=PolygonMarkedMap.PolygonMarkedMap.
Module N:=NormalizedMarkedRays.NormalizedMarkedRays.
Section Polygon.
Context `{Univalence}(Z:BAut@{Set _} Bool)(C X:Set)(a:C->C)(cap:X<~>Join Z C)(arc:Z->forall y,y=a y)
 (tour:merely {y:C & {s:Bool<~>Z & IsEquiv(polygon_tour(polar_labels Z) C a arc y s)}}).
Context (j:Join Bool Z<~>C)(perm:Z<~>Z).
Let v:=j(joinl true).
Context (s:a v=j(joinl false))(halves:forall t,arc t v @ s=ap j (zigzag true false (perm t)))
 (signed:negb_baut_bool Z==perm)(src:Bool->X)(beta:forall bit,cap(src bit)=joinr(if bit then v else a v)).
Let h:=M.normalized_rays Z C X a cap arc tour j perm s halves signed src beta.
Let T:=polar_labels Z.
Definition read:=equiv_functor_join (equiv_idmap:Z<~>Z) j^-1 oE cap.
Definition ray:=P.flag_ray T C a j s cap src beta.
Let result:=ltac:(let t:=type of h in lazymatch t with _ = ?k=>exact k end).
Local Ltac align x y:=lazymatch x with ?f ?a=>lazymatch y with ?g ?b=>align f g; align a b | _=>idtac end
 | _=>first [constr_eq x y| first [is_const x;is_const y;unify x y|idtac]] end.
Local Opaque FlagAngleTransport.FlagAngleTransport.angle P.flag_ray.
Definition computes:result=N.N.in_normalized src (N.marked src T read ray).
Proof.
 unfold result,N.marked,N.N.in_normalized. cbn [pr1 pr2].
 lazymatch goal with |- (?ix;(?g;?a)) = (?ix';(?f;?b)) =>
  let l:=eval cbv beta iota zeta delta [N.angular FlagAngleTransport.FlagAngleTransport.canonical] in g in
  let h:=eval cbv beta iota zeta delta [N.angular FlagAngleTransport.FlagAngleTransport.canonical read T] in f in
  align l h; refine (ap (fun cert=>(ix;(g;cert))) (path_forall a b _))
 end.
 intros []; reflexivity.
Defined.
End Polygon.
End NormalizedTourRays.
