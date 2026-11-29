From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
From HoTT.Spaces Require Import Circle.
Require TorusClass.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module EdgeCoefficients.
Module T:=TorusClass.TorusClass.
Section Coefficient.
Context `{Univalence}(A:AbGroup).
Local Notation Y:=K(A,3).
Local Notation Y1:=(loops Y).
Local Notation Y2:=(loops Y1).
Local Definition e:=T.circle_maps_to_loops Y1.
Definition coefficient(f:Circle->Y2):A := (pequiv_loops_em_g A 3)^-1* (snd (e f)).
Definition single(a:A):Circle->Y2 := e^-1 (1,pequiv_loops_em_g A 3 a).
Definition normalization (f:Circle->Y2):merely(single (coefficient f)=f).
Proof.
 apply (Trunc_functor (-1) (fun p=>equiv_inj e p)).
 refine (Trunc_functor (-1) (fun p=>eisretr e _ @ p) _).
 unfold coefficient. generalize (e f). intros [c d].
 pose proof (@merely_path_is0connected _ Y2 (T.second_connected A) 1 c) as p.
 strip_truncations. destruct p. apply tr, path_prod; [reflexivity|].
 exact (eisretr (pointed_equiv_equiv (pequiv_loops_em_g A 3)) d).
Defined.
Definition beta(a:A):coefficient(single a)=a.
Proof. unfold coefficient,single. rewrite eisretr. exact (eissect (pointed_equiv_equiv (pequiv_loops_em_g A 3)) a). Defined.
End Coefficient.
End EdgeCoefficients.
