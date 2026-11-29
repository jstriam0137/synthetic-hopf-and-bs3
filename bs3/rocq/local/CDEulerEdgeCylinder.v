Require CDProjectiveRotations.
(** Read the actual interchange of the two join inputs on the entire signed
    meridian. Both substitutions retain the naturality 2-path. *)
From HoTT Require Import Basics Types Pointed Cubical.PathSquare Homotopy.Join
  Homotopy.Suspension Homotopy.HSpaceS1 Spaces.Spheres.
Require Import ProjectivePlane.
Require CDEulerHopfInput CDExteriorCancellation CDNormalizerCentralRectangle.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDEulerEdgeCylinder.
Local Notation C:=(Sphere@{Set} 1).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation Y:=(Join@{Set Set Set} Bool Q).
Local Notation J:=(Join@{Set Set Set} C C).
Local Notation O2:=two_point_origin@{Set Set Set _}.
Local Definition change {A B:Type}{f g:A->B}{h k:f==g}(w:forall z,h z=k z)
  {x y:A}(r:x=y):sq_GGGG (w x) (w y) 1 1 (CDExteriorCancellation.CDExteriorCancellation.cylinder h r)=CDExteriorCancellation.CDExteriorCancellation.cylinder k r.
Proof.
  destruct r. unfold CDExteriorCancellation.CDExteriorCancellation.cylinder. cbn [concat_Ap].
  generalize (w x). generalize (k x). intros t v. destruct v. reflexivity.
Defined.
Section Edge.
Context `{Univalence}.
Local Definition column_beta (a b:C)(x:J):
  ap (fun w=>CDEulerHopfInput.CDEulerHopfInput.action w x) (jglue a b)=
  ap CDEulerHopfInput.CDEulerHopfInput.read (CDProjectiveRotations.CDProjectiveRotations.edge O2 a (HopfStage.complex_conj b) (CDEulerHopfInput.CDEulerHopfInput.input x)).
Proof.
  refine (ap_compose (fun w:J=>CDProjectiveRotations.CDProjectiveRotations.euler O2 w (CDEulerHopfInput.CDEulerHopfInput.input x)) CDEulerHopfInput.CDEulerHopfInput.read _ @ _).
  apply (ap (ap CDEulerHopfInput.CDEulerHopfInput.read)). unfold CDProjectiveRotations.CDProjectiveRotations.euler.
  exact (Join_rec_beta_jglue _ _
    (fun u v=>CDProjectiveRotations.CDProjectiveRotations.edge O2 u (HopfStage.complex_conj v) (CDEulerHopfInput.CDEulerHopfInput.input x)) a b).
Defined.
Let edge:=ltac:(let t:=type of (column_beta North North) in
  lazymatch t with forall x,_ = ap _ (?e _ _ _ (?i x))=>exact e end).
Local Opaque CDProjectiveRotations.CDProjectiveRotations.edge CDProjectiveRotations.CDProjectiveRotations.euler.
Definition read_column (a b c d:C):=
  change (column_beta a b) (jglue c d).
Definition read_meridian (a b c d:C):=
  CDNormalizerCentralRectangle.CDNormalizerCentralRectangle.change_parameter CDEulerHopfInput.CDEulerHopfInput.input _ _ CDEulerHopfInput.CDEulerHopfInput.read (edge O2 a (HopfStage.complex_conj b))
    (jglue c d) _ (CDEulerHopfInput.CDEulerHopfInput.input_edge c d).
End Edge.

(** Distribute the two postcompositions in the actual Euler edge before
    taking its naturality square.  This keeps the original exterior paths. *)
Section Distribute.
Context {X T V:Type}(f:X->T)(r:T->V)
  {y0 y1 y2 y3:T}{x0 x1 x2:X}
  (u:y0=y1)(v:y1=f x0)(w:x0=x1)(k:x1=x2)
  (s:f x2=y2)(t:y2=y3).
Local Definition distribute:
  ap r ((u@v) @ (ap f (w@k) @ (s@t)))=
  ap r (u@v) @ (ap (r o f) w @ ap r (ap f k @ (s@t))).
Proof.
  rewrite (ap_pp r (u@v) _), (ap_pp f w k), (concat_pp_p (ap f w) _ _),
    (ap_pp r (ap f w) _), <- (ap_compose f r w). reflexivity.
Defined.
End Distribute.

Section Pieces.
Context `{Univalence} (a b:C).
Local Definition terms (z:Y):=ltac:(let h:=eval cbv beta zeta delta [CDProjectiveRotations.CDProjectiveRotations.edge] in (CDProjectiveRotations.CDProjectiveRotations.edge O2 a b z) in
  lazymatch h with (?u @ ?v) @ (ap ?f (?w @ ?k) @ (?s @ ?t))=>
    exact (distribute f CDEulerHopfInput.CDEulerHopfInput.read u v w k s t) end).
Local Definition part_before (z:Y):=ltac:(let t:=type of (terms z) in
  lazymatch t with _ = ?p @ (_ @ _)=>exact p end).
Local Definition part_middle (z:Y):=ltac:(let t:=type of (terms z) in
  lazymatch t with _ = _ @ (?p @ _)=>exact p end).
Local Definition part_after (z:Y):=ltac:(let t:=type of (terms z) in
  lazymatch t with _ = _ @ (_ @ ?p)=>exact p end).
Local Opaque CDProjectiveRotations.CDProjectiveRotations.edge CDEulerHopfInput.CDEulerHopfInput.read CDProjectiveRotations.CDProjectiveRotations.Xsweep CDProjectiveRotations.CDProjectiveRotations.Zmul CDProjectiveRotations.CDProjectiveRotations.XZ.
Definition pieces {x y:Y}(r:x=y):
  sq_GGGG (terms x) (terms y) 1 1
    (CDExteriorCancellation.CDExteriorCancellation.cylinder (fun z=>ap CDEulerHopfInput.CDEulerHopfInput.read (CDProjectiveRotations.CDProjectiveRotations.edge O2 a b z)) r)=
    sq_concat_v (CDExteriorCancellation.CDExteriorCancellation.cylinder part_before r)
      (sq_concat_v (CDExteriorCancellation.CDExteriorCancellation.cylinder part_middle r) (CDExteriorCancellation.CDExteriorCancellation.cylinder part_after r)).
Proof.
  refine (change terms r @ CDExteriorCancellation.CDExteriorCancellation.compose part_before (fun z=>part_middle z @ part_after z) r @ _).
  exact (ap (sq_concat_v (CDExteriorCancellation.CDExteriorCancellation.cylinder part_before r)) (CDExteriorCancellation.CDExteriorCancellation.compose part_middle part_after r)).
Defined.
End Pieces.

Local Definition insert {T:Type}{n x y y' s s':T}
  (pre:n=x)(mid:x=y)(corr:y=y')(central:x=y')(p:central=mid@corr)
  (post:y=s)(endcorr:s=s'):
  (pre @ (mid @ post)) @ endcorr=pre @ (central @ (corr^ @ (post @ endcorr))).
Proof. destruct pre,mid,corr,p^,post,endcorr. reflexivity. Defined.

Section Corrected.
Context `{Univalence}.
Local Notation m:=sgop_s1.
Local Notation bar:=HopfStage.complex_conj.
Local Definition last (a b:C)(z:Y):=ltac:(
  let h:=constr:(terms a b z) in let hty:=type of h in
  lazymatch hty with ?full=_ =>
    let ty:=type of full in lazymatch ty with _ = ?rd (functor_join ?id ?rot (functor_join ?raw (functor_join ?raw ?i) ?v)) =>
      let s:=constr:(CDProjectiveRotations.CDProjectiveRotations.origin_flip) in let st:=type of s in
      lazymatch st with ?r=negb => unify r raw end;
      exact (ap (fun f:Bool->Bool=>rd (functor_join id rot (functor_join f (functor_join f i) v))) s)
    end end).
Let display (a b:C)(z:Y):=ltac:(
  let h:=constr:(CDNormalizerCentralRectangle.CDNormalizerCentralRectangle.selected_motion (m a b) (m a (bar b)) z) in
  let u:=constr:(terms a b z) in
  let ty:=type of u in
  lazymatch ty with _ = ?pre @ (?mid @ ?post)=>
    let t:=type of h in lazymatch t with ?central = ?m0 @ ?corr=>
      unify mid m0;
      exact (whiskerR u (last a b z) @ insert pre mid corr central h post (last a b z))
    end
  end).
Local Opaque CDProjectiveRotations.CDProjectiveRotations.Xsweep CDProjectiveRotations.CDProjectiveRotations.Zmul CDProjectiveRotations.CDProjectiveRotations.XZ CDEulerHopfInput.CDEulerHopfInput.read.
Local Transparent CDProjectiveRotations.CDProjectiveRotations.edge.
Definition normalized_edge (a b:C)(z:Y):=ltac:(let t:=type of (display a b z) in
  lazymatch t with ?p @ ?s = _=>
    let w:=constr:(ap CDEulerHopfInput.CDEulerHopfInput.read (CDProjectiveRotations.CDProjectiveRotations.edge O2 a b z)) in
    unify w p; exact (w @ s) end).
Definition central_pasting (a b:C){x y:Y}(r:x=y):=ltac:(
  let t:=type of (display a b x) in
  lazymatch t with _ = _ @ (_ @ _) =>
    let post:=constr:(fun z:Y=>ltac:(let t:=type of (display a b z) in
      lazymatch t with _ = _ @ (_ @ ?p)=>exact p end)) in
    let mid:=constr:(CDNormalizerCentralRectangle.CDNormalizerCentralRectangle.central (m a b) (m a (bar b))) in
    let pre:=constr:(part_before a b) in
    exact (change (display a b) r @ CDExteriorCancellation.CDExteriorCancellation.compose pre (fun z=>mid z @ post z) r @
      ap (sq_concat_v (CDExteriorCancellation.CDExteriorCancellation.cylinder pre r)) (CDExteriorCancellation.CDExteriorCancellation.compose mid post r)) end).
End Corrected.

Section JoinEvaluation.
Context {A B T V:Type}(lo:A->T)(hi:B->T)(path:forall a b,lo a=hi b)(f:T->V)
  (new_hi:B->V)(cap:forall b,f (hi b)=new_hi b).
Local Definition correct_join (x:Join A B):
  f (Join_rec lo hi path x)=
  Join_rec (fun a=>f (lo a)) new_hi (fun a b=>ap f (path a b) @ cap b) x.
Proof.
  revert x. snapply Join_ind_FFlFr.
  - intro a. reflexivity.
  - exact cap.
  - intros a b. exact (whiskerR (ap (ap f) (Join_rec_beta_jglue lo hi path a b)) (cap b) @
      (Join_rec_beta_jglue _ _ (fun a b=>ap f (path a b) @ cap b) a b)^ @ (concat_1p _)^).
Defined.
End JoinEvaluation.

Section Evaluation.
Context `{Univalence}.
Local Notation bar:=HopfStage.complex_conj.
Let e:=normalized_edge.
Let real (a:C)(z:Y):Sphere 2:=ltac:(let t:=type of (e a North z) in
  lazymatch t with ?x=_=>exact x end).
Let imaginary (b:C)(z:Y):Sphere 2:=ltac:(let t:=type of (e North b z) in
  lazymatch t with _ = ?x=>exact x end).
Definition normalized (a:J)(z:Y):=Join_rec (fun u=>real u z) (fun v=>imaginary (bar v) z)
  (fun u v=>e u (bar v) z) a.
Local Opaque CDProjectiveRotations.CDProjectiveRotations.edge CDProjectiveRotations.CDProjectiveRotations.rotate CDProjectiveRotations.CDProjectiveRotations.Xsweep CDProjectiveRotations.CDProjectiveRotations.origin_flip CDEulerHopfInput.CDEulerHopfInput.read.
Let original:J->Y->Sphere 2:=ltac:(
  let g:=constr:(fun (a:J)(z:Y)=>CDEulerHopfInput.CDEulerHopfInput.read (CDProjectiveRotations.CDProjectiveRotations.euler O2 a z)) in
  let ref:=eval cbv beta zeta delta [e normalized_edge] in (e North (bar North)) in
  let act:=eval cbv beta zeta delta [CDProjectiveRotations.CDProjectiveRotations.euler] in (fun z:Y=>g (joinl North) z) in
  lazymatch ref with fun z=>ap ?rd (?ed ?base _ _ z) @ _=>
    lazymatch act with fun z=>?rd' (Join_rec _ _ (fun a b=>?ed' ?base' a (_ b) z) _)=>
      unify rd rd'; unify ed ed'; unify base base'; exact g end end).
Definition recovers (a:J)(z:Y):original a z=normalized a z.
Proof.
  let t:=eval cbv beta zeta delta [original CDProjectiveRotations.CDProjectiveRotations.euler] in (original a z) in
  lazymatch t with ?rd (Join_rec ?lo ?hi ?meth _)=>
    exact (correct_join lo hi meth rd (fun v=>imaginary (bar v) z)
      (fun v=>last North (bar v) z) a) end.
Defined.
Definition actual_action (a x:J):CDEulerHopfInput.CDEulerHopfInput.action a x=normalized a (CDEulerHopfInput.CDEulerHopfInput.input x):=recovers a (CDEulerHopfInput.CDEulerHopfInput.input x).
End Evaluation.
End CDEulerEdgeCylinder.
