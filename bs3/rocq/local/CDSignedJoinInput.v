From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join.Core.
From Octonionic Require Import JoinRec2Naturality BRDiagramReversal.
Require CDEulerJoinDiagram.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDSignedJoinInput.
Module J2:=CDEulerJoinDiagram.CDEulerJoinDiagram.
Section Change.
Context {X Y T:Type}(i:X->Y)(l r:Y->T)(e:l==r)
  (h:l o i == r o i)(m:forall x,h x=e(i x)).
Definition along {x y:X}(p:x=y)(s:i x=i y)(q:ap i p=s)(f:Y->T):
  ap (f o i) p=ap f s := ap_compose i f p @ ap (ap f) q.
Definition polygon {x y:X}(p:x=y)(s:i x=i y)(q:ap i p=s):
  rebase_polygon (along p s q l) (along p s q r) (m x) (m y) (concat_Ap h p)=
  concat_Ap e s.
Proof.
  unfold along. destruct p,q. cbn [ap_compose ap concat_Ap].
  generalize (m x). generalize (h x). intros u []. reflexivity.
Defined.
End Change.

Section Cells.
Context {A B C D Y T:Type}(i:Join C D->Y)
  (p:forall c d,i (joinl c)=i (joinr d))
  (input_beta:forall c d,ap i (jglue c d)=p c d)
  (l:A->Y->T)(r:B->Y->T)(e:forall a b,l a==r b).
Definition op (w:Join A B)(x:Join C D):T:=
  Join_rec (fun a=>l a (i x)) (fun b=>r b (i x)) (fun a b=>e a b (i x)) w.
Definition data:Join2Data A B C D T:=
  Build_Join2Data (fun a c=>l a (i (joinl c))) (fun a d=>l a (i (joinr d)))
    (fun b c=>r b (i (joinl c))) (fun b d=>r b (i (joinr d)))
    (fun a c d=>ap (l a) (p c d)) (fun b c d=>ap (r b) (p c d))
    (fun c a b=>e a b (i (joinl c))) (fun d a b=>e a b (i (joinr d)))
    (fun a b c d=>concat_Ap (e a b) (p c d)).
Let col (a:A)(b:B)(x:Join C D):ap (fun w=>op w x) (jglue a b)=e a b (i x):=
  Join_rec_beta_jglue (fun a=>l a (i x)) (fun b=>r b (i x)) (fun a b=>e a b (i x)) a b.
Definition raw `{Funext}:J2.diagram op=data.
Proof.
  unfold J2.diagram,data. srapply rebase_join2_data.
  - intros a c d. exact (along i (jglue c d) (p c d) (input_beta c d) (l a)).
  - intros b c d. exact (along i (jglue c d) (p c d) (input_beta c d) (r b)).
  - intros c a b. exact (col a b (joinl c)).
  - intros d a b. exact (col a b (joinr d)).
  - intros a b c d. exact (polygon i (l a) (r b) (e a b)
      (fun x=>ap (fun w=>op w x) (jglue a b)) (col a b) (jglue c d) (p c d) (input_beta c d)).
Defined.
Definition computes `{Funext} (a:Join A B)(x:Join C D):evaluate_join2 data a x=op a x:=
  ap (fun v=>evaluate_join2 v a x) raw^ @ J2.evaluates op a x.
End Cells.

Definition marked_interchange {T:Type}{w x y z:T}
  {p p':w=x}{q q':y=z}{r r':w=y}{s s':x=z}
  (a:p=p')(b:q=q')(c:r=r')(d:s=s')(u:r@q=p@s):
  rebase_polygon c d a b u=
    (sq_path^-1 (sq_GGGG a b c d (sq_path u^)))^.
Proof. destruct a,b,c,d. exact ((inv_V _)^ @ ap inverse (eissect sq_path u^)^). Defined.
End CDSignedJoinInput.
