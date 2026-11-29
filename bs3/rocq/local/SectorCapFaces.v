From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require CapLocalGraph FlagMarkedBoundary AngularCapLift AngularSector CapClosedFace.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module SectorCapFaces.
Section Face.
Context {S V E Y:Type}(l r:E->V)(X D:S->Type)(a b:forall s,D s->V+X s)(s:S)
 (read:Coeq l r->Y)(north:Y)(half:AngularSector.AngularSector.sector l r read north).
Local Notation M := (AngularSector.AngularSector.member half).
Local Notation ray := (AngularSector.AngularSector.radius half).
Local Notation Q := (AngularCapLift.AngularCapLift.cover read north).
Local Notation k := (AngularCapLift.AngularCapLift.map read north).
Local Notation old := (CapGluing.CapGluing.unsorted_cap l r X D a b s).
Local Notation lc := (CapGluing.CapGluing.start l (a s)).
Local Notation rc := (CapGluing.CapGluing.finish r (b s)).
Local Notation full := (CapLocalGraph.CapLocalGraph.graph l r X D a b s Q k).
Local Notation erase := (CapLocalGraph.CapLocalGraph.erase l r X D a b s Q k).
Definition member (u:V+X s):Type := match u with inl x=>M x | inr _=>Unit end.
Local Definition mark (u:V+X s):member u -> CapLocalGraph.CapLocalGraph.mark l r X s Q k u.
Proof.
 destruct u as [v|d].
 - exact (fun a=>AngularCapLift.AngularCapLift.label read north (coeq v) (ray v a)).
 - exact idmap.
Defined.
Local Definition ok (e:E+D s)(u:member(lc e))(v:member(rc e)):Type := Unit.
Local Definition rel (e:E+D s)(u:member(lc e))(v:member(rc e)):
 CapLocalGraph.CapLocalGraph.witness l r X D a b s Q k e (mark _ u) (mark _ v).
Proof.
 destruct e as [e|d]. 2: exact tt.
 exact (AngularCapLift.AngularCapLift.over_edge read north (cglue e) _ _ (AngularSector.AngularSector.commute half e u v)).
Defined.
Local Notation marked := (FlagMarkedBoundary.FlagMarkedBoundary.graph lc rc member ok).
Local Notation src := (FlagMarkedBoundary.FlagMarkedBoundary.src lc rc member ok).
Local Notation tgt := (FlagMarkedBoundary.FlagMarkedBoundary.tgt lc rc member ok).
Local Notation node := (CapLocalGraph.CapLocalGraph.node l r X s Q k).
Local Notation dart := (CapLocalGraph.CapLocalGraph.dart l r X D a b s Q k).
Local Notation l' := (CapLocalGraph.CapLocalGraph.source l r X D a b s Q k).
Local Notation r' := (CapLocalGraph.CapLocalGraph.target l r X D a b s Q k).
Local Definition vertex (x:sig member):node := (x.1;mark x.1 x.2).
Local Definition edge (x:{e:E+D s & {u:member(lc e) & {v:member(rc e) & ok e u v}}}):dart :=
  (x.1;(mark _ x.2.1;(mark _ x.2.2.1;rel x.1 _ _))).
Definition lift : marked->full := @functor_coeq _ _ src tgt _ _ l' r' edge vertex (fun _=>1) (fun _=>1).
Local Notation forget := (FlagMarkedBoundary.FlagMarkedBoundary.forget lc rc member ok).
Definition projects : erase o lift == forget.
Proof.
 snapply Coeq_ind; [reflexivity|]. intro e.
 refine (@transport_paths_FlFr _ _ (erase o lift) forget _ _ _ _ @ _).
 apply moveR_Vp_p_inv,equiv_p1_1q.
 refine (ap_compose lift erase _ @ ap (ap erase) (@functor_coeq_beta_cglue _ _ src tgt _ _ l' r' edge vertex (fun _=>1) (fun _=>1) e) @ _).
 rewrite concat_1p,concat_p1. exact (@Coeq_rec_beta_cglue _ _ l' r' _
   (fun z:node=>@coeq _ _ lc rc z.1)(fun d:dart=>@cglue _ _ lc rc d.1)(edge e)
   @ (@Coeq_rec_beta_cglue _ _ src tgt _ (fun z:sig member=>@coeq _ _ lc rc z.1)
     (fun d=>@cglue _ _ lc rc d.1) e)^).
Defined.
Context (i j m:E+D s)(p:lc i=lc m)(q:rc i=lc j)(h:rc j=rc m)
 (x:member(lc i))(y:member(rc i))(z:member(rc j)).
Local Notation bd := (FlagMarkedBoundary.FlagMarkedBoundary.boundary lc rc member ok i j m p q h x y z tt tt tt).
Definition boundary := lift o bd.
Definition boundary_agrees : erase o boundary == FlagMarkedBoundary.FlagMarkedBoundary.raw lc rc i j m p q h :=
 fun u=>projects (bd u) @ FlagMarkedBoundary.FlagMarkedBoundary.boundary_agreement lc rc member ok i j m p q h x y z tt tt tt u.
End Face.
End SectorCapFaces.
