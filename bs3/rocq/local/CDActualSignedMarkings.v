Require CDProjectiveRotations.
From HoTT Require Import Basics Types Truncations Cubical.PathSquare Homotopy.Join
  Homotopy.Suspension Spaces.Spheres.
Require CDEulerActualPasting CDNormalizerReadBack CDSignedNegativeRead CDSignedEulerFrame CDNormalizerSewn.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDActualSignedMarkings.
Local Notation C:=(Sphere@{Set} 1).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation bar:=HopfStage.complex_conj.
Local Notation glued:=CDEulerActualPasting.CDEulerActualPasting.glued.
Local Notation left_seam:=CDEulerActualPasting.CDEulerActualPasting.left_seam.
Local Notation right_seam:=CDEulerActualPasting.CDEulerActualPasting.right_seam.

Section Comparison.
Context `{Univalence}.
(** At either pole the corrected path and all of its three markings
    depend only on the two outer phases. *)
Definition pole_sample (a b:C):=ltac:(
  let ty:=type of (glued a b North North) in
  lazymatch ty with forall _ _, ?lhs = _=>exact lhs end).
Local Ltac column_field a b grab:=let ty:=type of (glued a b North North) in
 lazymatch ty with forall _ _, ?fr = _=>
  lazymatch fr with @exist _ _ ((?nt,?st), _) (@equiv_fun _ _ (_ ?tm ?bm _ _) _) =>grab nt st tm bm end end.
Definition top (a b:C):C:=ltac:(let grab x y m n:=exact x in column_field a b grab).
Definition bottom (a b:C):C:=ltac:(let grab x y m n:=exact y in column_field a b grab).
Local Definition picked_top (a b:C):=ltac:(let grab x y m n:=exact m in column_field a b grab).
Local Definition picked_bottom (a b:C):=ltac:(let grab x y m n:=exact n in column_field a b grab).

(** The outer row of each exterior is independent of the opposite
    phase. Evaluate that phase at the north pole in the read-back. *)
Local Definition picked_left (a:C)(q:Q):=ltac:(
  let h:=constr:(CDNormalizerReadBack.CDNormalizerReadBack.before a (bar North) q) in
  let ty:=type of h in
  lazymatch ty with @equiv_fun _ _ (_ _ _ ?m _) _ = _=>exact m end).
Local Definition picked_right (b:C)(q:Q):=ltac:(
  let h:=constr:(CDSignedNegativeRead.CDSignedNegativeRead.after_actual North (bar b) q) in
  let ty:=type of h in
  lazymatch ty with @equiv_fun _ _ (_ _ _ _ ?m) _ = _=>exact m end).
Definition left (a:C)(q:Q):C:=ltac:(
  let ty:=type of (picked_left a q) in lazymatch ty with _ = merid ?t=>exact t end).
Definition right (b:C)(q:Q):C:=ltac:(
  let ty:=type of (picked_right b q) in lazymatch ty with _ = ?p=>
    let t:=open_constr:(_ : C) in unify ((merid t)^) p; exact t end).

End Comparison.
Section Framing.
Context `{Univalence}.
Local Opaque CDEulerHopfInput.CDEulerHopfInput.read CDProjectiveRotations.CDProjectiveRotations.rotate
  CDProjectiveRotations.CDProjectiveRotations.Xsweep CDProjectiveRotations.CDProjectiveRotations.Zmul
  CDProjectiveRotations.CDProjectiveRotations.XZ CDProjectiveRotations.CDProjectiveRotations.phase_sum
  CDProjectiveRotations.CDProjectiveRotations.phase_difference CDEulerEdgeCylinder.CDEulerEdgeCylinder.last
  ProjectivePlane.two_point_origin HSpaceS1.sgop_s1 functor_join merid ap zigzag concat inverse.
Let apply_frame:=CDSignedEulerFrame.CDSignedEulerFrame.agreement top bottom left right.
Local Ltac next_domain term:=let ty:=type of term in lazymatch ty with forall (_:?d),_=>exact d end.
Local Ltac column term:=
 let ty:=type of term in lazymatch goal with |- ?x = ?label=>lazymatch ty with ?y = ?label' =>
   unify label label';
   let left_edge:=eval cbv beta iota zeta delta [CDSignedEulerFrame.CDSignedEulerFrame.column_north
     CDSignedEulerFrame.CDSignedEulerFrame.column_south CDSignedEulerFrame.CDSignedEulerFrame.edge
     CDEulerEdgeCylinder.CDEulerEdgeCylinder.normalized_edge CDProjectiveRotations.CDProjectiveRotations.edge] in x in
   let right_edge:=eval cbv beta iota zeta delta [CDSignedEulerFrame.CDSignedEulerFrame.column_north
     CDSignedEulerFrame.CDSignedEulerFrame.column_south CDSignedEulerFrame.CDSignedEulerFrame.edge
     CDEulerEdgeCylinder.CDEulerEdgeCylinder.normalized_edge CDProjectiveRotations.CDProjectiveRotations.edge] in y in
   unify left_edge right_edge; exact term end end.
Definition mark_top : ltac:(next_domain apply_frame).
Proof. intros a b; pose (candidate:=picked_top a b); column candidate. Defined.
Let with_top:=apply_frame mark_top.
Definition mark_bottom : ltac:(next_domain with_top).
Proof. intros a b; pose (candidate:=picked_bottom a b); column candidate. Defined.
Let with_bottom:=with_top mark_bottom.
#[local] Hint Opaque CDProjectiveRotations.CDProjectiveRotations.rotate : bs3locked.
Local Ltac row term:=
 let ty:=type of term in lazymatch goal with |- ?x = ?label=>lazymatch ty with ?y = ?label'=>
   unify label label';
   let v:=eval cbv beta iota zeta delta [CDSignedEulerFrame.CDSignedEulerFrame.real_row
     CDSignedEulerFrame.CDSignedEulerFrame.imaginary_row CDEulerEdgeCylinder.CDEulerEdgeCylinder.normalized] in x in
   lazymatch v with ap ?f ?arc=>lazymatch y with ap ?g ?arc'=>
     unify arc arc'; let p:=fresh "point" in pose (p:=@joinl Bool Q true);clearbody p;
     let fv:=eval hnf in (f p) in let gv:=eval hnf in (g p) in lazymatch fv with context [?rot ProjectivePlane.two_point_origin _] =>
     lazymatch gv with context [?rot' ProjectivePlane.two_point_origin _] =>
       unify rot rot' with bs3locked; unify fv gv end end;
     clear p;exact term end end end end.
Definition mark_left : ltac:(next_domain with_bottom).
Proof. intros a q; pose (candidate:=picked_left a q); row candidate. Defined.
Let with_left:=with_bottom mark_left.
Definition mark_right : ltac:(next_domain with_left).
Proof. intros a q; pose (candidate:=picked_right a q); row candidate. Defined.
Let with_right:=with_left mark_right.
Definition condition:=ltac:(let ty:=type of with_right in
  lazymatch ty with forall (_:?p), _=>exact p end).
End Framing.
End CDActualSignedMarkings.
