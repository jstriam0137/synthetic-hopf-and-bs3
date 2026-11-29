From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Spaces Require Import Circle.
Require Import OrbitDimension BoundaryCochains.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module CirclePairing.
Definition wave {Z:pType}(u:loops (loops Z)):=Circle_rec (loops Z) 1 u.
Definition value {Z:pType}(u:Circle->loops(loops Z))(z:Circle*Circle):loops Z:=wave (u(snd z)) (fst z).

Local Definition binary_path {X A B D:Type}(r:A->B->D)(f:X->A)(g:X->B){x y:X}(p:x=y):
 ap (fun t=>r(f t)(g t)) p =
 ap (fun t=>r t (g x)) (ap f p) @ ap (r (f y)) (ap g p).
Proof. destruct p. reflexivity. Defined.
Local Definition ap_unit {Z:pType}(u:loops(loops Z)):
 ap (fun r:loops Z=>r@1) u=u.
Proof.
 pose proof (concat_Ap (fun r:loops Z=>concat_p1 r) u) as q.
 exact ((concat_p1 _)^ @ q @ concat_1p _ @ ap_idmap u).
Defined.
Local Definition unit_ap {Z:pType}(u:loops(loops Z)):
 ap (fun r:loops Z=>1@r) u=u.
Proof.
 pose proof (concat_Ap (fun r:loops Z=>concat_1p r) u) as q.
 exact ((concat_p1 _)^ @ q @ concat_1p _ @ ap_idmap u).
Defined.
Definition wave_sum {Z:pType}(u v:loops(loops Z))(x:Circle):
 wave (u@v) x=wave u x @ wave v x.
Proof.
 revert x. refine (Circle_ind (fun x=>wave (u@v) x=wave u x @ wave v x) 1 _).
 rewrite (transport_paths_FlFr (f:=wave (u@v)) (g:=fun t=>wave u t @ wave v t) loop 1).
 rewrite (concat_p1 (ap (wave (u@v)) loop)^). apply moveR_Vp.
 rewrite (concat_p1 (ap (wave (u@v)) loop)). unfold wave. rewrite (Circle_rec_beta_loop (loops Z) 1 (u@v)).
 rewrite (binary_path (fun a b:loops Z=>a@b) (Circle_rec _ 1 u) (Circle_rec _ 1 v) loop).
 rewrite !(Circle_rec_beta_loop (loops Z) 1 u), !(Circle_rec_beta_loop (loops Z) 1 v).
 rewrite ap_unit,unit_ap. reflexivity.
Defined.
Definition wave_from_generator {Z:pType}(f:Circle->loops Z)(k:loops(loops Z))
 (p:f base=1)(q:ap f loop @ p=p @ k):forall x,f x=wave k x.
Proof.
 refine (Circle_ind (fun x=>f x=wave k x) p _).
 rewrite transport_paths_FlFr,concat_pp_p. apply moveR_Vp. unfold wave.
 rewrite Circle_rec_beta_loop. exact q^.
Defined.
Local Definition conjugate_out {X:Type}{x y:X}(p:x=y)(k:y=y):k@p^=p^@(p@k@p^).
Proof. destruct p. hott_simpl. Defined.
Section Representatives.
Context `{Univalence} (Z:pType)(cn:IsConnected (Tr 1) (loops Z)).
Definition all (f:Circle*Circle->loops Z):merely {u:Circle->loops(loops Z) & value u=f}.
Proof.
 pose (s:=fun q:Circle=> f (base,q)). pose (v:=fun q:Circle=>ap (fun t=>f(t,q)) loop).
 pose proof (BoundaryCochains.dimension_null 1 Circle dimension_circle (loops Z) cn s) as p.
 strip_truncations. 
 pose (m:=fun q:Circle=>(apD10 p q) @ v q @ (apD10 p q)^).
 apply tr. exists m. apply path_forall. intros [x q]. symmetry.
 refine (wave_from_generator (fun t=>f(t,q)) (m q) (apD10 p q)^ _ x).
 exact (conjugate_out (apD10 p q) (v q)).
Defined.
End Representatives.
End CirclePairing.
