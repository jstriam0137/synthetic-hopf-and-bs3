From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join.
Require Import ProjectivePlane UniversalAxis PolygonMarkedChart ProjectedPolarMarks.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module RecenteredRay.
Module P:=ProjectedPolarMarks.ProjectedPolarMarks.
Section Rays.
Context `{Univalence}(T:two_point_sets).
Let A:=polar_coeff T.
Let b:=point A.
Let base:A->polar_base:=fun k=>@exist two_point_sets polar_coeff T k.
Let E:=fun k:A=>b=k.
Let Y:=fun k:A=>polar_sphere(base k).
Let ray:forall k,E k->Y k:=fun k=>(@joinr T.1 (E k)).
Definition trace {k l:A}(p:k=l)(z:E k):
 transport polar_sphere (ap base p) (ray k z)=ray l (z@p).
Proof. destruct p. exact (ap (ray k) (concat_p1 z)^). Defined.
Definition recentered {k:A}(n:E k)(z:E k):
 based_polar_sphere T k n (joinr z)=trace n^ z.
Proof.
 destruct n. cbn [based_polar_sphere trace functor2_join functor_join_idmap].
 unfold based_polar_sphere. cbn. hott_simpl.
Defined.
Definition vertical (k:A)(z w:E k)(h:z=w):
 ap (fun t:{j:A & E j}=>(base t.1;ray t.1 t.2):{s:polar_base & polar_sphere s})
 (path_sigma' E 1 h)=path_sigma' polar_sphere (idpath(base k)) (ap (ray k) h).
Proof. destruct h. reflexivity. Defined.
Definition ray_path {k l:A}{z:E k}{z':E l}(p:k=l)(q:z@p=z'):
 ap (fun w:{k:A & E k}=>(base w.1;ray w.1 w.2):{t:polar_base & polar_sphere t})
   (path_sigma' E p (P.following z p @ q)) =
 path_sigma' polar_sphere (ap base p) (trace p z @ ap (ray l) q).
Proof.
 destruct p. change (ap (fun w:{k:A & E k}=>(base w.1;ray w.1 w.2):{t:polar_base & polar_sphere t})
   (path_sigma' E 1 ((concat_p1 z)^ @ q)) =
  path_sigma' polar_sphere (idpath (base k)) (ap (ray k) (concat_p1 z)^ @ ap (ray k) q)).
 rewrite <- ap_pp.
 apply vertical.
Defined.
End Rays.
End RecenteredRay.
