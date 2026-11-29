From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.WildCat Require Import Core Equiv.
From HoTT.Spaces Require Import Circle.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Module TorusClass.
Definition torus := (Circle * Circle)%type.
Local Definition loop_at_loop (Z:pType) (p:loops Z):(p=p)<~>loops (loops Z) :=
 equiv_concat_lr (concat_Vp p)^ (concat_Vp p) oE equiv_ap (equiv_concat_l p^ (point Z)) p p.
Definition circle_maps_to_loops `{Funext} (Z:pType):(Circle->loops Z)<~>(loops Z * loops (loops Z))%type :=
 equiv_sigma_prod0 _ _ oE equiv_functor_sigma_id (loop_at_loop Z) oE (equiv_Circle_rec (loops Z))^-1.
Definition coordinates `{Funext} (Z:pType):(torus->loops Z)<~>
 ((loops Z*loops (loops Z))*(loops (loops Z)*loops (loops (loops Z))))%type.
Proof.
 refine (equiv_functor_prod' (circle_maps_to_loops Z) (circle_maps_to_loops (loops Z)) oE _).
 refine ((equiv_prod_coind (fun _:Circle=>loops Z) (fun _:Circle=>loops (loops Z)))^-1 oE _).
 exact (equiv_functor_arrow' (equiv_idmap Circle) (circle_maps_to_loops Z) oE (equiv_uncurry Circle Circle (loops Z))^-1).
Defined.

Section Coefficient.
Context `{Univalence}(A:AbGroup).
Local Notation Y:=K(A,3).
Definition coefficient (f:torus->loops Y):A := (pequiv_loops_em_g A 3)^-1* (snd (snd (coordinates Y f))).
Definition single (a:A):torus->loops Y := (coordinates Y)^-1 ((1,1),(1,pequiv_loops_em_g A 3 a)).
Local Definition first_connected:IsConnected (Tr 0) (loops Y).
Proof. refine (isconnected_equiv' (Tr 0) _ (pointed_equiv_equiv (pequiv_loops_em_em A 2)) _). Defined.
Local Definition second_connected:IsConnected (Tr 0) (loops (loops Y)).
Proof. refine (isconnected_equiv' (Tr 0) _ (pointed_equiv_equiv (emap loops (pequiv_loops_em_em A 2) o*E pequiv_loops_em_em A 1)) _). Defined.
Definition normalization (f:torus->loops Y):merely (single (coefficient f)=f).
Proof.
 apply (Trunc_functor (-1) (fun p=>(equiv_inj (coordinates Y) p))).
 refine (Trunc_functor (-1) (fun p=>eisretr (coordinates Y) _ @ p) _).
 unfold coefficient. generalize (coordinates Y f). intros [[a b] [c d]].
 pose proof (@merely_path_is0connected _ (loops Y) first_connected 1 a) as p.
 pose proof (@merely_path_is0connected _ (loops (loops Y)) second_connected 1 b) as q.
 pose proof (@merely_path_is0connected _ (loops (loops Y)) second_connected 1 c) as r.
 strip_truncations. destruct p,q,r. apply tr. apply path_prod;[reflexivity|]. apply path_prod;[reflexivity|].
 apply eisretr.
Defined.
Definition coefficient_single (a:A):coefficient (single a)=a.
Proof. unfold coefficient,single. rewrite eisretr. exact (eissect (pointed_equiv_equiv (pequiv_loops_em_g A 3)) a). Defined.
Definition classes: Tr 0 (torus->loops Y)<~>A.
Proof.
 snapply equiv_adjointify.
 - exact (Trunc_rec coefficient).
 - exact (tr o single).
 - exact coefficient_single.
 - snapply Trunc_ind. { intro;exact _. } intro f. change (@tr 0 _ (single (coefficient f))=tr f). exact (Trunc_rec (fun e=>ap tr e) (normalization f)).
Defined.
End Coefficient.
End TorusClass.
