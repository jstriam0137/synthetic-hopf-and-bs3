From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces.BAut Require Import Bool.
Require Import UniversalAxis PolygonPolarChart PolygonSemicircles ProjectivePlane PolarAssembly.
Require SignedTourAtMarks NormalizedTourRays FlagCertificateComparison.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module NormalizedSignedCertificate.
Module S:=SignedTourAtMarks.SignedTourAtMarks.
Module R:=NormalizedTourRays.NormalizedTourRays.
Module F:=FlagCertificateComparison.FlagCertificateComparison.
Section Chart.
Context `{Univalence}(Z:BAut@{Set _} Bool)(C X:Set)(a:C->C)(r:X->X)
 (cap:X<~>Join Z C)(comm:cap o r==functor_join (negb_baut_bool Z) a o cap)(arc:Z->forall y,y=a y)
 (tour:merely {y:C & {s:Bool<~>Z & IsEquiv(polygon_tour(polar_labels Z) C a arc y s)}}).
Context (j:Join Bool Z<~>C)(perm:Z<~>Z).
Let v:=j(joinl true).
Context (s:a v=j(joinl false))(halves:forall t,arc t v @ s=ap j (zigzag true false (perm t)))
 (signed:negb_baut_bool Z==perm)(src:Bool->X)(move:r(src true)=src false).
Context (n k:C)(q:a n=k)(hn:n=v)(pn:cap(src true)=joinr n)(ps:cap(src false)=joinr k)
 (sq:ap cap move @ ps=comm (src true) @ ap (functor_join (negb_baut_bool Z) a) pn @ ap joinr q).
Definition beta:=S.beta Z C X a cap j src n k q hn pn ps.
Let raw:=S.certificate Z C X a r cap comm arc tour j perm s halves signed src move n k q hn pn ps sq.
Let normalized:=R.computes Z C X a cap j s src beta.
Local Ltac component k:=let t:=type of raw in lazymatch t with
 {m:_ & {c:_ & prod _ (prod (_ = ?original) (_ = ?target))}}=>k original target end.
Local Opaque S.beta S.K.action S.K.chart S.K.anchored
  R.P.flag_ray R.N.A.angle R.N.A.canonical R.N.M.maps.
Local Ltac align x y:=lazymatch x with
 | ?f ?a=>lazymatch y with ?g ?b=>align f g;align a b | _=>idtac end
 | _=>first [constr_eq x y|is_const x;is_const y;unify x y|idtac] end.
Let target:=ltac:(component ltac:(fun c u=>exact u)).
Let old:=ltac:(let t:=type of normalized in lazymatch t with ?x = _=>exact x end).
Let new:=ltac:(let t:=type of normalized in lazymatch t with _ = ?x=>exact x end).
Let reindex:target=new.
Proof.
 let x:=eval cbv beta zeta delta [target] in target in
 let y:=eval cbv beta zeta delta [old beta] in old in align x y.
 exact normalized.
Defined.
Definition certificate:=ltac:(component ltac:(fun original target=>
 exact (@F.change_presentation H X r src move original original target new 1 reindex raw))).
End Chart.
End NormalizedSignedCertificate.
