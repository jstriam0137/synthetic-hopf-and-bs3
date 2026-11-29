From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Join.TriJoin.
Require CDCarrierDoubleRead CDNormalizerCarrierColumns.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierEquatorialImage.
Import CDCarrierDoubleRead.CDCarrierDoubleRead.
Import CDCarrierColumnInduction.CDCarrierColumnInduction.
Local Definition change_three {A B C T:Type}(F:A->B->C->T){a a'}{b b'}{c c'}
 (ha:a=a')(hb:b=b')(hc:c=c'):F a b c=F a' b' c'.
Proof. rewrite ha. exact (ap011 (F a') hb hc). Defined.
Definition compare_three {A B C T V:Type}(G:A->B->C->V)(R0:V->T)(F:A->B->C->T)
 (h:forall a b c,F a b c=R0 (G a b c)) {a a' b b' c c'}
 (x:a=a')(y:b=b')(z:c=c'):
 h a b c @ ap R0 (change_three G x y z) = change_three F x y z @ h a' b' c'.
Proof. destruct x,y,z. exact ((concat_p1 _) @ (concat_1p _)^). Defined.
Section Real.
Universe j. Constraint Set < j.
Context `{Funext}(h:functor_join@{Set Set Set Set Set Set j} negb negb==idmap).
Local Notation D:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.eq_column.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation K:=(Join@{Set Set Set} Bool Unit).
Local Notation L:=(Join@{Set Set Set} Q Unit).
Local Notation Y:=(TriJoin Bool Bool Bool).
Local Notation plane:=(CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.P.plane Bool Bool Bool).
Let core:=(@joinl Q Unit).
Local Notation emb:=(CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.read_map Bool Bool).
Local Notation local_edge:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge.
Local Notation local_beta:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta.
Local Notation plane_beta:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.plane_beta.
Local Notation left_mark:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.left_mark.
Local Notation expected:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.expected.
Local Notation equatorial_image:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.equatorial_image.
Context (b:Bool).
Definition common_shape:shape Bool Q:=
 Build_shape (fun a=>joinl (negb a)) joinl (joinr (negb b)) (joinr b)
 (fun i=>h(joinl i)) (fun a=>jglue (negb a) (negb b)) (fun a=>jglue a b).
Definition initial:col common_shape:=D Bool negb h b.
Definition disk_chart:chart common_shape core:=
 Build_chart common_shape core (fun a=>ap core (h(joinl a)))
 (fun a=>local_edge Bool (negb a) (joinl (negb b))) (fun a=>local_edge Bool a (joinl b))
 (fun _=>1) (fun a=>(local_beta Bool (negb a) (negb b))^) (fun a=>(local_beta Bool a b)^).
Definition final_chart:chart common_shape plane:=
 Build_chart common_shape plane (fun a=>ap plane (h(joinl a)))
 (fun a=>jglue (negb a) (joinl (negb b))) (fun a=>jglue a (joinl b))
 (fun _=>1) (fun a=>plane_beta Bool Bool (negb a) (negb b)) (fun a=>plane_beta Bool Bool a b).
Context (k:Bool).
Definition read_chart:chart (target disk_chart) (emb k):=
 Build_chart (target disk_chart) (emb k) (fun a=>ap plane (h(joinl a)))
 (fun a=>jglue (negb a) (joinl (negb b))) (fun a=>jglue a (joinl b))
 (left_mark Bool negb h Bool k) (fun a=>expected Bool Bool k (negb a) (negb b)) (fun a=>expected Bool Bool k a b).
Definition twice:=fused disk_chart read_chart.
Let chosen:=equatorial_image Bool negb h Bool k b.
Local Ltac extract_mark_unused := let t:=eval cbv beta zeta delta [chosen equatorial_image] in chosen in multimatch t with context[path_forall ?f ?g ?h0] =>
 let d:=constr:(path_forall f g h0) in exact d end.
Local Ltac decompose pick := let t:=eval cbv beta zeta delta [chosen equatorial_image] in chosen in lazymatch t with internal_paths_rew_r _ (_ @ internal_paths_rew_r _ (ap011 _ ?p ?q) ?l) _ => pick l p q end.
Let hl:betaL twice=betaL final_chart:=ltac:(decompose ltac:(fun l p q=>exact l)).
Let hp:betaP twice=betaP final_chart:=ltac:(decompose ltac:(fun l p q=>exact p)).
Let hq:betaQ twice=betaQ final_chart:=ltac:(decompose ltac:(fun l p q=>exact q)).
Let adjust (ll:forall i,ap plane (sl common_shape i)=edgeL final_chart i)
 (pp:forall i,ap plane (sp common_shape i)=edgeP final_chart i)
 (qq:forall i,ap plane (sq common_shape i)=edgeQ final_chart i):chart common_shape plane:=
 Build_chart common_shape plane (edgeL final_chart) (edgeP final_chart) (edgeQ final_chart) ll pp qq.
Let rechoose:=change_three (fun l p q=>(mapped (adjust l p q) initial:col (target final_chart))) hl hp hq.
Local Opaque C.compose C.mapped C.chain ap011 path_forall concat_p1 concat_pV Join_rec_beta_jglue trijoin_rec_beta_join12 ap_compose.
Definition given:chosen=composite disk_chart read_chart initial @ rechoose.
Proof.
cbv beta iota zeta delta [chosen equatorial_image CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.drawing_equator rechoose change_three composite mapped adjust hl hp hq initial core twice fused betaL betaP betaQ edgeL edgeP edgeQ disk_chart read_chart final_chart].
reflexivity. Defined.
Let chart_change (z:observation common_shape true false):=
 change_three (fun l p q=>(push (adjust l p q) true false z:observation (target final_chart) true false)) hl hp hq.
Definition action (z:observation common_shape true false):
 push read_chart true false (push disk_chart true false z)=push final_chart true false z:=
 equivalent disk_chart read_chart true false z @ chart_change z.
Definition commute:
 (ap (push read_chart true false) (reads disk_chart true false initial) @ reads read_chart true false (mapped disk_chart initial)) @
 ap (observe (target final_chart) true false) chosen=
 action (observe common_shape true false initial) @ reads final_chart true false initial.
Proof.
 rewrite given,ap_pp. unfold action.
 refine (concat_p_pp _ _ _ @ whiskerR (coherent core (emb k) common_shape initial disk_chart read_chart true false) _
  @ concat_pp_p _ _ _ @ _ @ concat_p_pp _ _ _).
 apply whiskerL. exact (compare_three (fun l p q=>(mapped (adjust l p q) initial:col (target final_chart)))
  (observe (target final_chart) true false)
  (fun l p q=>(push (adjust l p q) true false (observe common_shape true false initial):observation (target final_chart) true false))
  (fun l p q=>reads (adjust l p q) true false initial) hl hp hq).
Defined.
End Real.
End CDCarrierEquatorialImage.
