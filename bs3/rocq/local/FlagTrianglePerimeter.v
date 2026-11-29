From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces Require Import Circle.
Require FlagMarkedBoundary ConeShiftedEdges.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module FlagTrianglePerimeter.
Inductive corner := low | mid | high.
Inductive side := short | next | outer.
Definition src (s:side):corner:=match s with short=>low | next=>mid | outer=>low end.
Definition tgt (s:side):corner:=match s with short=>mid | next=>high | outer=>high end.
Definition rim:=Coeq src tgt.
Local Notation dart:=(@cglue side corner src tgt).
Definition tour:Circle->rim:=Circle_rec rim (coeq low) (dart short @ dart next @ (dart outer)^).
Section Triangle.
Context {V E:Type}(l r:E->V)(i j k:E)(p:l i=l k)(q:r i=l j)(h:r j=r k).
Definition vertex (c:corner):V:=match c with low=>l i|mid=>r i|high=>r j end.
Definition edge (s:side):E:=match s with short=>i|next=>j|outer=>k end.
Definition source (s:side):vertex(src s)=l(edge s):=
 match s with short=>1|next=>q|outer=>p end.
Definition target (s:side):vertex(tgt s)=r(edge s):=
 match s with short=>1|next=>1|outer=>h end.
Definition view:rim->Coeq l r:=functor_coeq edge vertex source target.
Local Notation basepath:=(@cglue E V l r).
Local Definition word := FlagMarkedBoundary.FlagMarkedBoundary.word l r i j k p q h.
Local Definition words:ap view (dart short @ dart next @ (dart outer)^)=word.
Proof.
 rewrite !ap_pp,ap_V. unfold view. rewrite (functor_coeq_beta_cglue edge vertex source target short),
   (functor_coeq_beta_cglue edge vertex source target next), (functor_coeq_beta_cglue edge vertex source target outer).
 cbn [source target edge ap inverse]. rewrite !concat_1p,!concat_p1.
 unfold word,FlagMarkedBoundary.FlagMarkedBoundary.word. rewrite !inv_pp,ap_V,inv_V.
 rewrite !concat_pp_p. reflexivity.
Defined.
Definition on_circle:view o tour==FlagMarkedBoundary.FlagMarkedBoundary.raw l r i j k p q h.
Proof.
 snapply Circle_ind;[reflexivity|].
 refine (@transport_paths_FlFr _ _ (view o tour) (FlagMarkedBoundary.FlagMarkedBoundary.raw l r i j k p q h) _ _ _ _ @ _).
 apply moveR_Vp_p_inv,equiv_p1_1q.
 exact (ap_compose tour view loop @ ap (ap view) (Circle_rec_beta_loop rim _ _) @ words @
   (Circle_rec_beta_loop _ _ word)^).
Defined.
End Triangle.
End FlagTrianglePerimeter.
