From HoTT Require Import Basics Types Pointed Homotopy.Join.Core Homotopy.HSpaceS1 Spaces.Spheres.
Require Import ProjectivePlane.
Require CDJoinedCorrection CDEulerExterior CDEulerExteriorCalculus CDProjectiveRotations.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDNegativeExterior.
Module J:=CDJoinedCorrection.CDJoinedCorrection.
Module E:=CDEulerExterior.CDEulerExterior.
Module K:=CDEulerExteriorCalculus.CDEulerExteriorCalculus.
Module R:=CDProjectiveRotations.CDProjectiveRotations.
Local Notation m:=equiv_p1_1q.
Local Definition revmarks {X}{x y:X}{p q u v:x=y}(a:p=u)(s:u=v)(b:q=v):
  (a @ s @ b^)^=b @ s^ @ a^.
Proof. destruct a,s,b. reflexivity. Defined.
Local Definition right_paste {X}{x y:X}{n:x=x}{s:y=y}(e:n=1)(d:s=1)
  {p q r:x=y}(u:p=q)(v:q=r):
  concat_p_pp p 1 s @ whiskerR (m u) s @ concat_pp_p 1 q s @
    whiskerL 1 (E.flagged e d v) @ concat_p_pp 1 n r=
    E.flagged (idpath (idpath x) @@ e) (idpath (idpath y) @@ d) (u@v).
Proof. revert n e. refine (paths_ind_r _ _ _). revert s d. refine (paths_ind_r _ _ _).
  destruct u,v,p. reflexivity. Defined.
Section Core.
Context {I A B:Type}(l:A->A)(u v w r:B->B)(F:I->B->B){t t':I}(step:t=t')
  (xz:v o u==w o v)(zm:F t==r o w)(i j:A)(q:B).
Local Notation Z t:=(functor_join (idmap:A->A) t).
Let X:=functor_join l v.
Let Hx(z:Join A B):=(functor_join_compose idmap u l v z)^ @
  functor2_join (fun x:A=>idpath (l x)) xz z @ functor_join_compose l v idmap w z.
Let Hz(z:Join A B):=functor2_join (fun x:A=>idpath x) zm z @ functor_join_compose idmap w idmap r z.
Let h z:=ap (Z r) (Hx z).
Let k z:=(Hz (X z))^.
Let tail (z:Join A B):=ap (fun i=>Z (F i) (X z)) step.
Let arc:=zigzag i j q. Let axis:=@zigzag A B (l i) (l j).
Let xb:=J.normalized_beta l v i j q.
Let cr z:=J.normalized_beta idmap r (l i) (l j) z.
Let cb (b:B->B):=J.normalized_beta idmap b (l i) (l j) (v q).
Let start_mark:=K.chain (X o Z u) (Z r) arc (J.composite_beta idmap u l v i j q) (cr (v (u q))).
Let next_mark:=K.chain (Z w o X) (Z r) arc (J.composite_beta l v idmap w i j q) (cr (w (v q))).
Let second_mark:=K.chain X (Z r o Z w) arc xb (J.composite_beta idmap w idmap r (l i) (l j) (v q)).
Let after_mark (t:I):=K.chain X (Z (F t)) arc xb (cb (F t)).
Let start_path:=ap r (xz q).
Let middle_path:=(zm (v q))^.
Let last_path:=ap (fun a=>F a (v q)) step.
Local Definition same_mark:next_mark=second_mark.
Proof.
  unfold next_mark,second_mark. rewrite !K.sequential.
  exact (K.nest X (Z w) (Z r) arc xb (cb w) (cr (w (v q)))).
Defined.
Local Definition first_cell:concat_Ap h arc=m (start_mark @ ap axis start_path @ next_mark^).
Proof.
  unfold h. refine (K.post (Z r) Hx arc @ _).
  refine (K.post_disk (Z r) axis (xz q) r axis cr _ _ _ _ _ _).
  exact (E.cross l u v w xz i j q).
Defined.
Local Definition second_cell:concat_Ap k arc=m (second_mark @ ap axis middle_path @ (after_mark t)^).
Proof.
  unfold k. rewrite (E.reverse (fun z=>Hz (X z)) arc), (K.pre X Hz arc),
    (K.change_path Hz xb), (E.combine w r (F t) zm (l i) (l j) (v q)),!K.pre_flat,E.reverse_mark.
  apply (ap m). rewrite K.pre_angle,revmarks,ap_V. reflexivity.
Defined.
Let ep (x:A):=ap_const step (@joinl A B (l x)).
Local Definition last_cell:concat_Ap tail arc=E.flagged (ep i) (ep j)
  (after_mark t @ ap axis last_path @ (after_mark t')^).
Proof.
  unfold tail.
  refine (K.pre X (fun z=>ap (fun a=>Z (F a) z) step) arc @ _).
  rewrite (K.change_path (fun z=>ap (fun a=>Z (F a) z) step) xb),
    (E.parameter idmap F step (l i) (l j) (v q)),!K.pre_flag.
  exact (ap (E.flagged (ep i) (ep j)) (K.pre_angle _ _ _ _ _ _ _)).
Defined.
Let pole (a:A):=idpath (idpath (@joinl A B (l a))) @@ (idpath (idpath (@joinl A B (l a))) @@ ep a).
Definition negative:
  concat_Ap (fun z=>h z @ (k z @ tail z)) arc=E.flagged (pole i) (pole j)
    (start_mark @ ap axis (start_path @ (middle_path @ last_path)) @ (after_mark t')^).
Proof.
  rewrite (J.vertical h (fun z=>k z @ tail z) arc),(J.vertical k tail arc),
    first_cell,second_cell,last_cell,!right_paste,same_mark,!E.join_marks,!ap_pp.
  reflexivity.
Defined.
End Core.
Section Actual.
Context `{Univalence}.
Local Notation C:=(Sphere@{Set} 1).
Local Notation O:=two_point_origin@{Set Set Set _}.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation mul:=sgop_s1.
Local Notation bar:=HopfStage.complex_conj.
Local Opaque R.rotate R.rotate_mul R.mirror_rotate R.phase_difference.
(** The entire negative exterior of the rotation edge, from the
    raw transverse reflection to the outgoing axial square. *)
Definition post_meridian (a b:C)(i j:Bool)(q:Q):=ltac:(
  let p:=constr:(mul a b) in let s:=constr:(mul a (bar b)) in
  let k:=constr:(R.mirror_rotate O s) in let v:=type of k in let ty:=eval cbv beta zeta in v in
  let m:=constr:(R.rotate_mul O p (bar s)) in let mt:=type of m in let mz:=eval cbv beta zeta in mt in
  lazymatch ty with forall z,functor_join ?l ?id (?u z) = ?w (functor_join ?l ?id z) =>
  lazymatch mz with forall z,?F _ z = ?r (_ z) =>
    exact (negative l u (functor_join l id) w r F (R.phase_difference a b) k m i j q)
  end end).
End Actual.
End CDNegativeExterior.
