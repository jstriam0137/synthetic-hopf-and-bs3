From HoTT Require Import Basics Types Pointed.
Require Import BasedDoubleAction ProductDoubleLoops DoubleActionLaws.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Section Pair.
Context {A B:Type}(a:A)(b:B).
Let x:=(a,b).

Definition pair_mult (u v:second_loops a)(s t:second_loops b):
 pair_double a b (u@v) (s@t)=pair_double a b u s @ pair_double a b v t.
Proof.
 pose (l:=pair_double a b u s). pose (r:=pair_double a b v t).
 refine (_ @ pair_double_eta a b (l@r)). apply (ap011 (pair_double a b)).
 - symmetry. exact (ap_pp (@ap _ _ fst x x) l r @ ap011 concat (pair_double_fst a b u s) (pair_double_fst a b v t)).
 - symmetry. exact (ap_pp (@ap _ _ snd x x) l r @ ap011 concat (pair_double_snd a b u s) (pair_double_snd a b v t)).
Defined.
Definition pair_first (u:second_loops a):pair_double a b u 1=direct_action (fun x:A=>(x,b)) a u.
Proof.
 pose (i:=fun x:A=>(x,b)). pose (v:=direct_action i a u).
 refine (_ @ pair_double_eta a b v). apply (ap011 (pair_double a b)).
 - exact ((direct_id a u)^ @ direct_composite i fst a u).
 - exact ((direct_const b a u)^ @ direct_composite i snd a u).
Defined.
Definition pair_second (u:second_loops b):pair_double a b 1 u=direct_action (fun x:B=>(a,x)) b u.
Proof.
 pose (i:=fun x:B=>(a,x)). pose (v:=direct_action i b u).
 refine (_ @ pair_double_eta a b v). apply (ap011 (pair_double a b)).
 - exact ((direct_const a b u)^ @ direct_composite i fst b u).
 - exact ((direct_id b u)^ @ direct_composite i snd b u).
Defined.
Definition pair_decompose (u:second_loops a)(v:second_loops b):
 pair_double a b u v=direct_action (fun x:A=>(x,b)) a u @ direct_action (fun x:B=>(a,x)) b v:=
 ap011 (pair_double a b) (concat_p1 u)^ (concat_1p v)^ @ pair_mult u 1 1 v @ ap011 concat (pair_first u) (pair_second v).
End Pair.
Definition pair_diag {A:Type}(a:A)(v:second_loops a):pair_double a a v v=direct_action (fun x:A=>(x,x)) a v.
Proof.
 pose (f:=fun x:A=>(x,x)). refine (_ @ pair_double_eta a a (direct_action f a v)).
 apply (ap011 (pair_double a a));
 exact ((direct_id a v)^ @ direct_composite f _ a v).
Defined.
