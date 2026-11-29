From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq.
Require ThreeRaySegments.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ThreeRayGraphRelabel.
Import ThreeRaySegments.ThreeRaySegments.
Section Edges.
Context {V E N A D:Type}(l r:E->V)(color:V->labels N A D)
 (adj:forall i,adjacent(color(l i))(color(r i))).
Let drawing:=@Coeq_rec _ _ l r _ (ray o color) (fun i=>segment _ _ (adj i)).
Definition shifted (k:E){u v:V}(s:u=l k)(t:v=r k):
 adjacent (color u)(color v).
Proof.
 revert u s. refine (paths_ind_r (l k) _ _). revert v t. refine (paths_ind_r (r k) _ _).
 exact (adj k).
Defined.
Definition read_edge (k:E){u v:V}(s:u=l k)(t:v=r k):
 ap drawing (ap coeq s @ cglue k @ ap coeq t^)
 =segment (color u) (color v) (shifted k s t).
Proof.
 revert u s. refine (paths_ind_r (l k) _ _). revert v t. refine (paths_ind_r (r k) _ _).
 cbn [ap inverse]. rewrite concat_1p,concat_p1.
 exact (@Coeq_rec_beta_cglue _ _ l r _ (ray o color) (fun i=>segment _ _ (adj i)) k).
Defined.
Section Map.
Context {V' E':Type}(l' r':E'->V')(v:V'->V)(e:E'->E)
 (s:v o l'==l o e)(t:v o r'==r o e).
Definition map:=functor_coeq e v s t.
Definition adjacency (k:E'):=shifted (e k) (s k) (t k).
Definition dart (k:E'):ap (drawing o map) (cglue k)
   =segment (color(v(l' k))) (color(v(r' k))) (adjacency k):=
 ap_compose map drawing _ @ ap (ap drawing) (functor_coeq_beta_cglue e v s t k)
   @ read_edge (e k) (s k) (t k).
End Map.
End Edges.
End ThreeRayGraphRelabel.
