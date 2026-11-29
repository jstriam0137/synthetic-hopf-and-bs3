From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Pushout.
From HoTT.Spaces Require Import Circle.
Require Import FlagCells.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module FlagDrawingRelabel.
Local Definition compensate {X Y:Type}(f:X->Y){a b c d:X}(p:a=b)(s:a=c)(r:b=d)(t:c=d)
 (k:p @ r=s @ t):ap f t @ (ap f r)^=(ap f s)^ @ ap f p.
Proof.
 apply moveL_Vp. refine (concat_p_pp _ _ _ @ _).
 exact (whiskerR ((ap_pp f s t)^ @ ap (ap f) k^ @ ap_pp f p r) _ @ concat_pp_V _ _).
Defined.
Definition relabel {K P:FlagPresentation}(p:K=P):=
 equiv_path _ _ (ap FlagCells.flag_graph p).
Definition boundary {K P:FlagPresentation}(p:K=P)(t:flag_triangle K)(z:Circle):
 relabel p (FlagCells.boundary_loop K (t,z))=FlagCells.boundary_loop P (transport flag_triangle p t,z).
Proof. destruct p. reflexivity. Defined.
Definition graph_point {K P:FlagPresentation}(p:K=P)(v:FlagCells.flag_graph K):
 equiv_path _ _ (ap flag_realization p) (pushl v)=pushl(relabel p v).
Proof. destruct p. reflexivity. Defined.

Section Comparison.
Context {K P:FlagPresentation}(p:K=P){Y X:Type}
 (graph:FlagCells.flag_graph P->Y)(center:flag_triangle P->Y)
 (radius:forall t z,graph(FlagCells.boundary_loop P(t,z))=center t).
Let physical:=@Pushout_rec _ _ _ (FlagCells.boundary_loop P) (@fst (flag_triangle P) Circle) Y
   graph center (fun z=>radius (fst z) (snd z)).
Context (index:flag_realization K->X)(f:X->Y)(a:FlagCells.flag_graph K->X)(b:flag_triangle K->X)
 (vertex:forall v,index(pushl v)=a v)(face:forall t,index(pushr t)=b t)
 (arc:forall t z,a(FlagCells.boundary_loop K(t,z))=b t)
 (beta:forall t z,ap index (pglue' (FlagCells.boundary_loop K) (@fst (flag_triangle K) Circle) (t,z))
     @ face t=vertex (FlagCells.boundary_loop K(t,z)) @ arc t z)
 (nodes:forall v,graph(relabel p v)=f(a v))
 (faces:forall t,center(transport flag_triangle p t)=f(b t))
 (radii:forall t z,(ap graph (boundary p t z) @ radius (transport flag_triangle p t) z) @ faces t=
      nodes (FlagCells.boundary_loop K(t,z)) @ ap f (arc t z)).
Definition comparison:{h:physical o equiv_path _ _ (ap flag_realization p)==f o index &
 forall v,h (pushl v)=(ap physical (graph_point p v) @ nodes v) @ (ap f (vertex v))^}.
Proof.
 destruct p. unshelve eexists.
 { snapply Pushout_ind.
 - intro v. exact (nodes v @ (ap f (vertex v))^).
 - intro t. exact (faces t @ (ap f (face t))^).
 - intros [t z]. refine (@transport_paths_FlFr _ _ _ _ _ _ _ _ @ _). apply moveR_Vp_p_inv.
   pose (g:=pglue' (FlagCells.boundary_loop K) (@fst (flag_triangle K) Circle) (t,z)).
   change (ap physical g @ (faces t @ (ap f (face t))^)=
     (nodes (FlagCells.boundary_loop K (t,z)) @ (ap f (vertex (FlagCells.boundary_loop K(t,z))))^) @ ap (f o index) g).
   pose (r:=radii t z). cbn [boundary ap transport] in r. rewrite concat_1p in r.
   rewrite (@Pushout_rec_beta_pglue _ _ _ (FlagCells.boundary_loop K) (@fst (flag_triangle K) Circle) Y
     graph center (fun z=>radius (fst z) (snd z)) (t,z)).
   rewrite concat_p_pp,r,concat_pp_p,concat_pp_p. apply whiskerL.
   rewrite (ap_compose index f g).
   exact (compensate f (ap index g) (vertex _) (face t) (arc t z) (beta t z)). }
 intro v. exact (whiskerR (concat_1p _) _)^.
Defined.
Definition compare:=comparison.1.
Definition at_graph:=comparison.2.
End Comparison.
End FlagDrawingRelabel.
