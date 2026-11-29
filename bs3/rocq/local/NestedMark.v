From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Algebra.Groups Require Import Group.
Require Import CoverStabilizer WindingPushout.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Section Mark.
Context `{Funext}{X:Type}(V I:X->Type)(pv:forall x,IsHSet (V x))(pi:forall x,IsHSet (I x))
 (forget:forall x,V x->I x).
Let A:=sig I.
Let sigs:=fun y:A=>hfiber (forget y.1) y.2.
Let sets:forall y,IsHSet(sigs y):=fun y=>@istrunc_sigma _ _ 0 (pv y.1) (fun _=>@istrunc_succ (-1) _ (@istrunc_paths _ (-1) (pi y.1) _ _)).
Context (x:X)(i:I x)(v:V x)(vi:forget x v=i).
Let a:A:=(x;i).
Let s:sigs a:=(v;vi).
Let inc:=WindingPushout.group_action_on_paths (@pr1 X I) a.
Local Definition projection_path {y y':A}(p:y=y')(u:sigs y):
 (transport sigs p u).1=transport V (ap pr1 p) u.1.
Proof. destruct p. reflexivity. Defined.
Definition nested_mark_fixed (g:Pi1 [A,a])(fixes:monodromy V pv x v (inc g)=v):
 monodromy sigs sets a s g=s.
Proof. apply path_sigma_hprop. refine (_ @ fixes).
 revert g fixes. simple refine (Trunc_ind _ _). intros p _. exact (projection_path p s).
Defined.
End Mark.
