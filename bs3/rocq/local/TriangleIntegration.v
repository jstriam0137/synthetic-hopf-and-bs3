From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
Require Import FlagCells.
Require GraphIntegration GraphCochains.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module TriangleIntegration.
Module K:=GraphIntegration.GraphIntegration.
Module G:=GraphCochains.GraphCochains.
Section Triangles.
Context `{Univalence}{I:Type}(F:I->FlagPresentation)(Q:forall t,flag_realization (F t)->Type)
 (Z:pType).
Local Notation E:=(fun t=>flag_edge (F t)).
Local Notation V:=(fun t=>flag_vertex (F t)).
Local Notation src:=(fun t=>flag_src(F t)).
Local Notation tgt:=(fun t=>flag_tgt(F t)).
Local Definition qg i (x:FlagCells.flag_graph(F i)):=Q i (pushl x).
Context (k:G.edges E V src tgt qg Z)(i:I)(d:flag_triangle (F i)).
Local Notation P:=(F i).
Local Notation Qg:=(qg i).
Local Notation C:=(@coeq _ _ (flag_src P) (flag_tgt P)).
Local Notation a:=(flag_first P d).
Local Notation b:=(flag_last P d).
Local Notation c:=(flag_long P d).
Local Notation e1:=(@cglue _ _ (flag_src P) (flag_tgt P) a).
Local Notation e2:=(@cglue _ _ (flag_src P) (flag_tgt P) b).
Local Notation e3:=(@cglue _ _ (flag_src P) (flag_tgt P) c).
Local Notation j1:=(ap C (flag_12 P d)).
Local Notation j2:=(ap C (flag_23 P d)).
Local Notation j3:=(ap C (flag_01 P d)).
Local Notation step:=(K.step E V src tgt qg Z k i).
Definition first_sample (u:Qg(C(flag_src P a))):=transport Qg e1 u.
Definition middle_sample (u:Qg(C(flag_src P a))):=transport Qg e2 (transport Qg (e1@j1) u).
Definition long_sample (u:Qg(C(flag_src P a))):=transport Qg (e1@j1@e2@j2) u.
Definition word(u:Qg(C(flag_src P a))):
 step (FlagCells.flag_word P d) u =
 k i a (first_sample u) @ k i b (middle_sample u) @ (k i c (long_sample u))^.
Proof.
 unfold FlagCells.flag_word. repeat rewrite (K.step_product E V src tgt qg Z k i).
 repeat rewrite (K.step_inverse E V src tgt qg Z k i). repeat rewrite (K.step_node E V src tgt qg Z k i). repeat rewrite (K.step_edge E V src tgt qg Z k i).
 unfold first_sample,middle_sample,long_sample. rewrite transport_pV. hott_simpl.
Defined.
Local Definition at_angle (x:Circle):=FlagCells.boundary_loop P (d,x).
Definition start (v:Q i (pushr d)):Qg (C(flag_src P a)) :=
 transport (Q i) (pglue' (FlagCells.boundary_loop P) (@fst (flag_triangle P) Circle) (d,base))^ v.
Definition evaluate (v:Q i (pushr d))(x:Circle):Z :=
 G.realize E V src tgt qg Z k (i;(at_angle x; transport (Q i) (pglue (d,x))^ v)).
Definition generator (v:Q i (pushr d)):
 ap (evaluate v) loop =
 k i a (first_sample (start v)) @ k i b (middle_sample (start v)) @ (k i c (long_sample (start v)))^.
Proof.
 refine (_ @ word (start v)).
 pose (u:=fun x:Circle=>transport (Q i) (pglue' (FlagCells.boundary_loop P) (@fst (flag_triangle P) Circle) (d,x))^ v).
 pose (h:=K.h E V src tgt qg Z k i).
 pose proof (K.trace Qg h (point Z) at_angle u loop (fun _=>1) (fun _=>1)) as z.
 rewrite concat_1p,concat_p1 in z. refine (z @ _).
 apply (ap (fun p=>step p (start v))). unfold at_angle,FlagCells.boundary_loop.
 apply Circle_rec_beta_loop.
Defined.
End Triangles.
End TriangleIntegration.
