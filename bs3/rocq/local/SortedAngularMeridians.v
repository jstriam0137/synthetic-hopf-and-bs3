From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require SortedRimCone MeridianFromCodes ThreeRayRim MixedAngularCharts.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SortedAngularMeridians.
Local Ltac align x y:=tryif constr_eq x y then idtac else lazymatch x with ?f ?a=>lazymatch y with ?g ?b=>align f g;align a b|_=>idtac end | _=>first [is_const x;is_const y;unify x y|idtac] end.
Local Notation labels:=ThreeRaySegments.ThreeRaySegments.labels.
Local Notation adjacent:=ThreeRaySegments.ThreeRaySegments.adjacent.
Local Notation ray:=ThreeRaySegments.ThreeRaySegments.ray.
Local Notation segment:=ThreeRaySegments.ThreeRaySegments.segment.
Local Notation oray:=OuterConeContraction.OuterConeContraction.ray.
Local Notation wire:=OuterConeContraction.OuterConeContraction.wire.
Local Notation chart:=MixedAngularCharts.MixedAngularCharts.chart.
Local Notation mixed:=MixedPolarMeridian.MixedPolarMeridian.path.
Local Notation Gstart:=CapGluing.CapGluing.start.
Local Notation Gfinish:=CapGluing.CapGluing.finish.
Local Notation sorted:=SortedGraphRadii.SortedGraphRadii.radial.
Local Notation compare:=MeridianFromCodes.MeridianFromCodes.comparison.
Local Notation at_node:=MeridianFromCodes.MeridianFromCodes.at_node.
Local Notation meridian:=MeridianFromCodes.MeridianFromCodes.meridian.
Local Notation draw:=EquatorialMeridianCone.EquatorialMeridianCone.draw.
Local Notation weights:=ThreeRayPolarRadius.ThreeRayPolarRadius.allowed.
Local Notation see:=ThreeRayRim.ThreeRayRim.include.
Local Notation coded:=ThreeRayRim.ThreeRayRim.label.
Local Notation nodded:=ThreeRayRim.ThreeRayRim.node.
Local Definition solve_node {Y:Type}{u v w x a b:Y}(p:u=v)(c:v=w)(k:w=x)
 (n:u=a)(t:a=b)(s:b=x)(j:a=w)(h:(p @ c) @ k=(n @ t) @ s)(law:t @ s=j @ k):p=(n @ j) @ c^.
Proof.
 apply moveL_pV. apply (equiv_inj (equiv_concat_r k _)).
 exact (h @ concat_pp_p _ _ _ @ whiskerL _ law @ concat_p_pp _ _ _).
Defined.
Section axial.
Context `{Univalence}{A D U V E:Type}{hA:IsHSet A}{hD:IsHSet D}(g:U<~>D)
 (one:IsTrunc 1 (Join A D))(l r:E->V)(X Z:A->Type)(a b:forall s,Z s->V+X s).
Local Notation side:=(fun u:U=>inr(g u):A+D).
Local Notation view:=(fun u:U=>@joinr A D (g u)).
Local Notation pole:=(@inl A D).
Local Notation mu:=(fun (s:A) u=>(jglue s (g u))^).
Local Notation rim:=(@MixedAngularCharts.MixedAngularCharts.axial_rim H Bool A U D g).
Local Notation change:=(functor_join (idmap:Bool->Bool) (equiv_functor_join (equiv_idmap:A<~>A) g)).
Let L:=Gstart l (CapGluing.CapGluing.global_a X Z a).
Let R:=Gfinish r (CapGluing.CapGluing.global_b X Z b).
Let obj:=Coeq L R.
Context (groupoid:IsTrunc 1 obj)(tag:V+sig X->labels Bool A D)(adj:forall e,adjacent(tag(L e))(tag(R e)))
 (f:obj->Join Bool (Join A D))(node:forall z,f(coeq z)=ray(tag z))
 (edge:forall e,ap f (cglue e) @ node(R e)=node(L e) @ segment _ _ (adj e))
 (ok:forall s z,weights (pole s) (tag(CapGluing.CapGluing.number_seed X s z))).
Let local_tag (z:V):=tag(inl z).
Let local_adj (e:E):=adj(inl e).
Let physical:=SortedRimCone.SortedRimCone.global l r X Z a b tag adj f node edge.
Let local_ok s (z:V):=ok s (inl z).
Context (code:V->Bool+U)(arr:forall e,wire (code(l e)) (code(r e)))
 (tags:forall z,local_tag z=coded side (code z))
 (read:Coeq l r->Join Bool U)(agrees:read==draw l r code arr).
Let p z:=AngularConeLabels.AngularConeLabels.axial_tag g (code z) (tags z).
Let ne e:=AngularConeLabels.AngularConeLabels.axial_wire g _ _ (tags(l e))(tags(r e))(local_adj e)(arr e).
Let wh s z:=AngularConeLabels.AngularConeLabels.axial_weight g s (code z)(tags z)(local_ok s z).
Let base:=compare one l r local_tag local_adj pole local_ok physical view mu code arr p ne wh read agrees.
Let bn:=at_node one l r local_tag local_adj pole local_ok physical view mu code arr p ne wh read agrees.
Let bm:=meridian one l r local_tag local_adj pole local_ok physical view mu code arr p ne wh read agrees.
Let post:=chart read change.
Let source:=SortedRimGeometry.SortedRimGeometry.rim l r X Z a b.
Definition axial_h (z:Coeq l r):f(source z)=post(joinr z):=base z @ rim(read z).
Let radial:=sorted l r X Z a b tag adj f node edge pole ok.
Local Notation seam:=(SortedRimGeometry.SortedRimGeometry.included l r X Z a b).
Local Notation part s:=(CapGluing.CapGluing.embed_equator l r (a s) (b s)).
Local Opaque EquatorialMeridianCone.EquatorialMeridianCone.compare MeridianFromCodes.MeridianFromCodes.comparison MixedPolarMeridian.MixedPolarMeridian.path MixedAngularCharts.MixedAngularCharts.chart MixedAngularCharts.MixedAngularCharts.axial_rim MixedMeridianComparison.MixedMeridianComparison.diagonal_rim.
Definition axial_m (s:A)(z:Coeq l r):
 ap f (seam s z)^ @ radial s (part s z)=axial_h z @ ap post (jglue s z)^.
Proof.
 refine (SortedRimCone.SortedRimCone.transfers l r X Z a b groupoid tag adj f node edge pole ok s z @ _).
 refine (bm s z @ _). unfold axial_h. refine (_ @ concat_p_pp _ _ _).
 lazymatch goal with |- ?u = ?v => idtac "LEFT" u; idtac "RIGHT" v end.
 match goal with |- ?x @ ?y = ?x' @ ?y' => let xx:=eval unfold base in x' in tryif constr_eq x xx then idtac "prefix equal" else idtac "prefix different" end.
 apply whiskerL. unfold post. exact (MixedAngularCharts.MixedAngularCharts.axial g read s z)^.
Defined.
Local Definition axial_law {x:labels Bool A D}(y:Bool+U)(h:x=coded side y):
 ThreeRayConeData.ThreeRayConeData.node x @ ap oray (AngularConeLabels.AngularConeLabels.axial_tag g y h)=
 (ap ray h @ nodded side y) @ EquatorialMeridianCone.EquatorialMeridianCone.vertex view y.
Proof. destruct h^. assert (hh:h=1) by apply path_ishprop. rewrite hh. destruct y;reflexivity. Defined.
Definition axial_node (z:V):=ltac:(
 let beta:=constr:(bn z) in let law:=constr:(axial_law (code z) (tags z)) in
 let t:=type of beta in let u:=type of law in
 lazymatch t with (?pre @ ?reading) @ ?vtx = ?n @ ?slide =>
 lazymatch u with ?tagx @ ?sl = ?encoded @ ?vv =>
 let phys:=constr:(node(inl z)) in
 let term:=constr:(solve_node pre reading vtx phys tagx slide encoded beta law) in
 exact (whiskerR term (rim(read(coeq z)))) end end).
End axial.
Section diagonal.
Context `{Univalence}{A D V E:Type}{hA:IsHSet A}{hD:IsHSet D}
 (one:IsTrunc 1 (Join A D))(l r:E->V)(X Z:D->Type)(a b:forall s,Z s->V+X s).
Local Notation side:=(@inl A D).
Local Notation view:=(@joinl A D).
Local Notation pole:=(@inr A D).
Local Notation mu:=(fun (s:D) u=>jglue u s).
Local Notation rim:=(@MixedMeridianComparison.MixedMeridianComparison.diagonal_rim H Bool A D).
Local Notation change:=(functor_join (idmap:Bool->Bool) (join_sym D A)).
Let L:=Gstart l (CapGluing.CapGluing.global_a X Z a).
Let R:=Gfinish r (CapGluing.CapGluing.global_b X Z b).
Let obj:=Coeq L R.
Context (groupoid:IsTrunc 1 obj)(tag:V+sig X->labels Bool A D)(adj:forall e,adjacent(tag(L e))(tag(R e)))
 (f:obj->Join Bool (Join A D))(node:forall z,f(coeq z)=ray(tag z))
 (edge:forall e,ap f (cglue e) @ node(R e)=node(L e) @ segment _ _ (adj e))
 (ok:forall s z,weights (pole s) (tag(CapGluing.CapGluing.number_seed X s z))).
Let local_tag (z:V):=tag(inl z).
Let local_adj (e:E):=adj(inl e).
Let physical:=SortedRimCone.SortedRimCone.global l r X Z a b tag adj f node edge.
Let local_ok s (z:V):=ok s (inl z).
Context (code:V->Bool+A)(arr:forall e,wire (code(l e)) (code(r e)))
 (tags:forall z,local_tag z=coded side (code z))
 (read:Coeq l r->Join Bool A)(agrees:read==draw l r code arr).
Let p z:=AngularConeLabels.AngularConeLabels.diagonal_tag (code z) (tags z).
Let ne e:=AngularConeLabels.AngularConeLabels.diagonal_wire _ _ (tags(l e))(tags(r e))(local_adj e)(arr e).
Let wh s z:=AngularConeLabels.AngularConeLabels.diagonal_weight s (code z)(tags z)(local_ok s z).
Let base:=compare one l r local_tag local_adj pole local_ok physical view mu code arr p ne wh read agrees.
Let bn:=at_node one l r local_tag local_adj pole local_ok physical view mu code arr p ne wh read agrees.
Let bm:=meridian one l r local_tag local_adj pole local_ok physical view mu code arr p ne wh read agrees.
Let post:=chart read change.
Let source:=SortedRimGeometry.SortedRimGeometry.rim l r X Z a b.
Definition diagonal_h (z:Coeq l r):f(source z)=post(joinr z):=base z @ rim(read z).
Let radial:=sorted l r X Z a b tag adj f node edge pole ok.
Local Notation seam:=(SortedRimGeometry.SortedRimGeometry.included l r X Z a b).
Local Notation part s:=(CapGluing.CapGluing.embed_equator l r (a s) (b s)).
Definition diagonal_m (s:D)(z:Coeq l r):
 ap f (seam s z)^ @ radial s (part s z)=diagonal_h z @ ap post (jglue s z)^.
Proof.
 refine (SortedRimCone.SortedRimCone.transfers l r X Z a b groupoid tag adj f node edge pole ok s z @ _).
 refine (bm s z @ _). unfold diagonal_h. refine (_ @ concat_p_pp _ _ _).
 lazymatch goal with |- ?u = ?v => idtac "LEFT" u; idtac "RIGHT" v end.
 match goal with |- ?x @ ?y = ?x' @ ?y' => let xx:=eval unfold base in x' in tryif constr_eq x xx then idtac "prefix equal" else idtac "prefix different" end.
 apply whiskerL. unfold post. exact (MixedAngularCharts.MixedAngularCharts.diagonal read s z)^.
Defined.
Local Definition diagonal_law {x:labels Bool A D}(y:Bool+A)(h:x=coded side y):
 ThreeRayConeData.ThreeRayConeData.node x @ ap oray (AngularConeLabels.AngularConeLabels.diagonal_tag y h)=
 (ap ray h @ nodded side y) @ EquatorialMeridianCone.EquatorialMeridianCone.vertex view y.
Proof. destruct h^. assert (hh:h=1) by apply path_ishprop. rewrite hh. destruct y;reflexivity. Defined.
Definition diagonal_node (z:V):=ltac:(
 let beta:=constr:(bn z) in let law:=constr:(diagonal_law (code z) (tags z)) in
 let t:=type of beta in let u:=type of law in
 lazymatch t with (?pre @ ?reading) @ ?vtx = ?n @ ?slide =>
 lazymatch u with ?tagx @ ?sl = ?encoded @ ?vv =>
 let phys:=constr:(node(inl z)) in
 let term:=constr:(solve_node pre reading vtx phys tagx slide encoded beta law) in
 exact (whiskerR term (rim(read(coeq z)))) end end).
End diagonal.
End SortedAngularMeridians.
