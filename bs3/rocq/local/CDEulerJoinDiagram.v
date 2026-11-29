(** Read the interchange cell from an actual binary action before identifying
    its edges with meridians. This retains the naturality 2-path of that action. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join.
From Octonionic Require Import JoinRec2Naturality JoinRec2Reversal.
Require CDEulerHopfInput.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDEulerJoinDiagram.
Section Read.
Context {A B C D P:Type}(f:Join A B->Join C D->P).
Let row (x:Join A B):JoinRecData C D P:=
  Build_JoinRecData (fun c=>f x (joinl c)) (fun d=>f x (joinr d)) (fun c d=>ap (f x) (jglue c d)).
Let column {x y:Join A B}(p:x=y)(v:Join C D):f x v=f y v:=ap (fun w=>f w v) p.
Let cell {x y:Join A B}(p:x=y)(c:C)(d:D):=
  concat_Ap (column p) (jglue c d).
Definition diagram:Join2Data A B C D P:=
  Build_Join2Data (fun a c=>f (joinl a) (joinl c)) (fun a d=>f (joinl a) (joinr d))
    (fun b c=>f (joinr b) (joinl c)) (fun b d=>f (joinr b) (joinr d))
    (fun a c d=>ap (f (joinl a)) (jglue c d)) (fun b c d=>ap (f (joinr b)) (jglue c d))
    (fun c a b=>column (jglue a b) (joinl c)) (fun d a b=>column (jglue a b) (joinr d))
    (fun a b c d=>cell (jglue a b) c d).
Let track {x y:Join A B}(p:x=y):JoinRecPath (row x) (row y):=
  Build_JoinRecPath _ _ _ (row x) (row y) (fun c=>column p (joinl c))
    (fun d=>column p (joinr d)) (cell p).
Local Definition identity_cell {X Y:Type}(g:X->Y){x y:X}(p:x=y):
  concat_Ap (fun z=>idpath (g z)) p=equiv_p1_1q (idpath (ap g p)).
Proof. destruct p. reflexivity. Defined.
Let track_id `{Funext} (x:Join A B):track (idpath x)=row_id (row x).
Proof.
  refine (ap (fun k=>Build_JoinRecPath _ _ _ (row x) (row x) (fun _=>1) (fun _=>1) k) _).
  funext c d. exact (identity_cell (f x) (jglue c d)).
Defined.
Let track_path `{Funext} {x y:Join A B}(p:x=y):row_to_path (track p)=ap row p.
Proof. destruct p. exact (ap row_to_path (track_id x) @ row_to_path_id _). Defined.
Local Definition rows `{Funext} (x:Join A B):rows_of_join2 diagram x=row x.
Proof.
  revert x. snapply Join_ind_FlFr; try reflexivity. intros a b. apply equiv_p1_1q.
  exact (rows_of_join2_beta diagram a b @ track_path (jglue a b)).
Defined.
Definition evaluates `{Funext} (x:Join A B)(y:Join C D):evaluate_join2 diagram x y=f x y.
Proof.
  refine (evaluate_by_rows diagram x y @ ap (fun v=>join_rec v y) (rows x) @ _).
  revert y. snapply Join_ind_FlFr; try reflexivity. intros c d. apply equiv_p1_1q.
  exact (join_rec_beta_jg (row x) c d).
Defined.
End Read.
Definition actual `{Univalence}:=diagram CDEulerHopfInput.CDEulerHopfInput.action.
Definition actual_evaluates `{Univalence}:=evaluates CDEulerHopfInput.CDEulerHopfInput.action.
End CDEulerJoinDiagram.
