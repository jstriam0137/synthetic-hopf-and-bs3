From HoTT Require Import Basics Types Truncations HSet.
From HoTT.Homotopy Require Import Join.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells SignedFlags.
Require OctahedralCarriers FlagIncidenceSupports.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module NormalGraphPaths.
Local Notation point := FlagIncidenceSupports.FlagIncidenceSupports.point.
Local Notation point_at := FlagIncidenceSupports.FlagIncidenceSupports.point_at.
Local Notation render := FlagIncidenceSupports.FlagIncidenceSupports.render.
Local Notation ray := FlagIncidenceSupports.FlagIncidenceSupports.as_ray.
Local Notation proj_at := FlagIncidenceSupports.FlagIncidenceSupports.point_at_ray.
Local Notation proj_point := FlagIncidenceSupports.FlagIncidenceSupports.render_point.
Section Rays.
Context {N A D K:Type}(read:K->N+(A+D)).
Definition lift_to (k:K){x:N+(A+D)}(p:read k=x) : point read k=point_at read k x p.
Proof. destruct p. reflexivity. Defined.
Definition projected_lift (k:K){x:N+(A+D)}(p:read k=x):
 ap (render read) (lift_to k p) @ proj_at read k x p = proj_point read k @ ap ray p.
Proof. destruct p. exact (concat_1p _ @ (concat_p1 _)^). Defined.
Context `{Funext} (n:N)(w:FlagIncidenceSupports.FlagIncidenceSupports.occur read
   (@FlagIncidenceSupports.FlagIncidenceSupports.normal N A D) n).
Local Definition to_node (k:K)(eq:read k=inl n) : point read k=joinl(n;w) :=
 lift_to k eq @ ap joinl (path_sigma_hprop (n;tr (k;eq)) (n;w) 1).
Local Definition projected_node (k:K)(eq:read k=inl n) :
 ap (render read) (to_node k eq) = proj_point read k @ ap ray eq.
Proof.
 pose (mark:=FlagIncidenceSupports.FlagIncidenceSupports.occur read (@FlagIncidenceSupports.FlagIncidenceSupports.normal N A D)).
 pose (a:=@exist N mark n (tr (@exist K (fun t=>read t=inl n) k eq))).
 pose (b:=@exist N mark n w).
 pose (v:=path_sigma_hprop a b 1).
 refine (ap_pp (render read) (lift_to k eq) (ap joinl v) @ _).
 refine (whiskerL _ ((ap_compose joinl (render read) v)^ @ ap_compose pr1 joinl v @ _) @ projected_lift k eq).
 exact (ap (ap joinl) (ap_pr1_path_sigma_hprop a b 1)).
Defined.
Definition in_normal (c:Contr (FlagIncidenceSupports.FlagIncidenceSupports.support read))
 (k j:K)(a:read k=inl n)(b:read j=inl n)(p:point read k=point read j) :
 ap (render read) p @ (proj_point read j @ ap ray b) = proj_point read k @ ap ray a.
Proof.
 assert (h:p=to_node k a @ (to_node j b)^) by apply path_ishprop.
 refine (whiskerR (ap (ap (render read)) h @ ap_pp (render read) _ _ @ (1 @@ ap_V (render read) _)) _ @ _).
 rewrite <- (projected_node j b). exact (concat_pV_p _ _ @ projected_node k a).
Defined.
End Rays.

Section Graph.
Context `{Funext}{I D:Type} `{Finite I,Finite D}(i:I)
  (inh:merely I)(other:forall k,merely(other_axis I k))(L:I->Type)(sign:forall k,merely(L k))
  (hs:IsHSet(L i))(orient:forall k,L k->D)(bit:flag_vertex(signed_axis_presentation I L)->Bool).
Local Notation col := (OctahedralCarriers.OctahedralCarriers.vertex i inh other L orient bit).
Local Notation draw := (OctahedralCarriers.OctahedralCarriers.drawn i inh other L sign hs orient bit).
Local Notation h := (OctahedralCarriers.OctahedralCarriers.graph_isotopy i inh other L sign hs orient bit).
Context (v:flag_vertex(signed_axis_presentation I L)).
Local Definition evaluate {f g:forall z,FlagIncidenceSupports.FlagIncidenceSupports.support(col z)} (p:f=g) :
 ap10 (ap draw p) (coeq v)=ap (render (col v)) (apD10 p v).
Proof. destruct p. reflexivity. Defined.
Definition at_normal (n:Bool)(a:col v true=inl n)(b:col v false=inl n):
 h (coeq v) @ (proj_point (col v) false @ ap ray b) = proj_point (col v) true @ ap ray a.
Proof.
 unfold OctahedralCarriers.OctahedralCarriers.graph_isotopy.
 refine (whiskerR (evaluate _) _ @ _).
 refine (in_normal (col v) n (tr (true;a)) _ _ _ a b _).
 exact (OctahedralCarriers.OctahedralCarriers.vertex_contract i inh other L sign hs orient bit v).
Defined.
End Graph.
End NormalGraphPaths.
