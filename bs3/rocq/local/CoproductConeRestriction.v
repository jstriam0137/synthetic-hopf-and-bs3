From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require ConeBoundaryRestriction CapGluing.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CoproductConeRestriction.
Local Notation section:=OuterConeContraction.OuterConeContraction.section.
Local Notation ray:=OuterConeContraction.OuterConeContraction.ray.
Local Notation wire:=OuterConeContraction.OuterConeContraction.wire.
Local Notation segment:=OuterConeContraction.OuterConeContraction.segment.
Local Notation cones:=OuterConeContraction.OuterConeContraction.cones.
Local Notation radius:=OuterConeContraction.OuterConeContraction.radius.
Local Notation walk:=OuterConeContraction.OuterConeContraction.walk.
Local Notation step:=ConeBoundaryRestriction.ConeBoundaryRestriction.edge_path.
Section Graph.
Context `{Funext}{N Q V E X D:Type}(l r:E->V)(a b:D->V+X).
Let L:=CapGluing.CapGluing.start l a.
Let R:=CapGluing.CapGluing.finish r b.
Local Notation rim:=(CapGluing.CapGluing.embed_equator l r a b).
Context (tag:V+X->N+Q)(links:forall e,wire(tag(L e))(tag(R e)))
 (f:Coeq L R->Join N Q)(node:forall v,f(coeq v)=ray(tag v))
 (edge:forall e,ap f (cglue e) @ node(R e)=node(L e) @ segment _ _ (links e))(c:cones L R tag links).
Let beta (e:E):ap rim (cglue e)=cglue(inl e):=Coeq_rec_beta_cglue _ _ _ e.
Let whole:=section L R tag links f node edge c.
Definition subcone:cones l r (tag o inl) (fun e=>links(inl e))
 :=(c.1;((fun v=>c.2.1(inl v));fun e=>c.2.2(inl e))).
Definition edge_at e:ap(f o rim)(cglue e) @ node(inl(r e))
 =node(inl(l e)) @ segment _ _ (links(inl e)):=
 ConeBoundaryRestriction.ConeBoundaryRestriction.whisker_edge rim f (cglue e) (cglue(inl e)) (beta e)
 (node(inl(l e)))(node(inl(r e))) _ (edge(inl e)).
Definition restricted:=section l r (tag o inl) (fun e=>links(inl e)) (f o rim) (node o inl) edge_at subcone.
Definition pull_beta e:
 apD (whole o rim) (cglue e)=step (f o rim) (cglue e) (node(inl(l e)))(node(inl(r e))) _
 (radius c.1 _ (c.2.1(inl(l e)))) (radius c.1 _ (c.2.1(inl(r e)))) (edge_at e)
 (walk c.1 _ _ (links(inl e)) _ _ (c.2.2(inl e))).
Proof.
 refine (ConeBoundaryRestriction.ConeBoundaryRestriction.apD_over rim _ whole (cglue e) (cglue(inl e)) (beta e) @ _).
 refine (whiskerL _ (ConeBoundaryRestriction.ConeBoundaryRestriction.section_beta L R tag links f node edge c (inl e)) @ _).
 exact (ConeBoundaryRestriction.ConeBoundaryRestriction.pull_step rim f (cglue e) (cglue(inl e)) (beta e)
  (node(inl(l e))) (node(inl(r e))) _ _ _ (edge(inl e)) _).
Defined.
Definition restrict:whole o rim=restricted.
Proof.
 refine (Coeq_ind_eta (whole o rim) @ _).
 apply (ap (fun d=>Coeq_ind _ (fun v=>whole (rim (coeq v))) d)).
 apply path_forall. exact pull_beta.
Defined.
End Graph.
End CoproductConeRestriction.
