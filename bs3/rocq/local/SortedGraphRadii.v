From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require CapGluing ThreeRayConeData.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SortedGraphRadii.
Module G:=CapGluing.CapGluing.
Module C:=ThreeRayConeData.ThreeRayConeData.
Import ThreeRaySegments.ThreeRaySegments.
Section Cap.
Context `{Funext}{S V E N A D:Type}{hA:IsHSet A}{hD:IsHSet D}(l r:E->V)
 (X Z:S->Type)(a b:forall s,Z s->V+X s).
Local Notation L:=(G.start l (G.global_a X Z a)).
Local Notation R:=(G.finish r (G.global_b X Z b)).
Local Notation left s := (G.start l (a s)).
Local Notation right s := (G.finish r (b s)).
Local Notation incl:=(G.include_cap_graph l r X Z a b).
Context (tag:V+sig X->labels N A D)(adj:forall e,adjacent(tag(L e))(tag(R e)))
 (f:Coeq L R->space N A D)(node:forall v,f(coeq v)=ray(tag v))
 (edge:forall e,ap f (cglue e) @ node (R e)=node (L e) @ segment _ _ (adj e)).
Let inside (s:S):=tag o G.number_seed X s.
Definition incident (s:S)(e:E + Z s):adjacent (inside s (left s e)) (inside s (right s e)).
Proof. destruct e as [e|e];[exact (adj(inl e))|exact (adj(inr(s;e)))]. Defined.
Definition vertex (s:S)(v:V+X s):f(incl s (coeq v))=OuterConeContraction.OuterConeContraction.ray (C.tag(inside s v)):=
 node _ @ C.node _.
Definition dart (s:S)(e:E + Z s):
 ap (f o incl s) (cglue e) @ vertex s (right s e)=vertex s (left s e) @
 OuterConeContraction.OuterConeContraction.segment _ _ (C.wire _ _ (incident s e)).
Proof.
 refine (whiskerR (ap_compose (incl s) f _ @ ap (ap f) (G.boundary_edge l r X Z a b s e)) _ @ _).
 destruct e as [e|e].
 - unfold vertex. refine (concat_p_pp _ _ _ @ whiskerR (edge(inl e)) _ @ concat_pp_p _ _ _ @ _).
   exact (whiskerL _ (C.segment_image _ _ (adj(inl e))) @ concat_p_pp _ _ _).
 - unfold vertex. refine (concat_p_pp _ _ _ @ whiskerR (edge(inr(s;e))) _ @ concat_pp_p _ _ _ @ _).
   exact (whiskerL _ (C.segment_image _ _ (adj(inr(s;e)))) @ concat_p_pp _ _ _).
Defined.
Context (pole:S->A+D)(ok:forall s v,ThreeRayPolarRadius.ThreeRayPolarRadius.allowed (pole s) (inside s v)).
Definition radial (s:S):forall z,f(incl s z)=joinr(C.angle(pole s)):=
 C.radial (left s) (right s) (inside s) (incident s) (f o incl s)
   (vertex s) (dart s) (pole s) (ok s).
End Cap.
End SortedGraphRadii.
