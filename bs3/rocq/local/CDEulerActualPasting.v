Require CDEulerHopfInput CDNormalizerProjectedDiamond.
From HoTT Require Import Basics Types Pointed Cubical.PathSquare Homotopy.Join
  Homotopy.Suspension Homotopy.HSpaceS1 Spaces.Spheres.
Require CDWeightedEulerPasting CDWeightedEulerMiddle CDEulerEdgeCylinder CDSignedNegativeRead
  CDNormalizerReadBack CDDirectExteriorMarks.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDEulerActualPasting.
Import CDWeightedEulerMiddle.CDWeightedEulerMiddle.
Import CDWeightedEulerPasting.CDWeightedEulerPasting.
Local Notation C:=(Sphere@{Set} 1).
Local Notation bar:=HopfStage.complex_conj.
Local Notation finish:=CDDirectExteriorMarks.CDDirectExteriorMarks.finish.
Local Ltac match_square h chart :=
  let ty:=type of chart in
  lazymatch ty with @equiv_fun _ _ _ ?s = _ => unify h s; exact chart end.
Section Phases.
Context `{Univalence} (a b c d:C).
Let q:=CDEulerHopfInput.CDEulerHopfInput.longitude (CDEulerHopfInput.CDEulerHopfInput.ratio c d).
Let diagram:=CDEulerEdgeCylinder.CDEulerEdgeCylinder.central_pasting a (bar b) (CDEulerHopfInput.CDEulerHopfInput.arc q).
Let before:=ltac:(let ty:=type of diagram in
  lazymatch ty with _ = sq_concat_v ?s _=>
    let v:=constr:(CDNormalizerReadBack.CDNormalizerReadBack.before a (bar b) q) in match_square s v end).
Let after:=ltac:(let ty:=type of diagram in
  lazymatch ty with _ = sq_concat_v _ (sq_concat_v _ ?s)=>
    let v:=constr:(CDSignedNegativeRead.CDSignedNegativeRead.after_actual a (bar b) q) in match_square s v end).
Let mid:=ltac:(let ty:=type of diagram in
  lazymatch ty with _ = sq_concat_v _ (sq_concat_v ?s _)=>
    let v:=constr:(marked_center a b c d) in match_square s v end).
Let center_frame:=ltac:(let ty:=type of mid in
  lazymatch ty with ?l = ?r=>
    let h:=constr:(agrees a b c d) in let t:=type of h in
    lazymatch t with ?z = _ =>
      unify r z.2; exact (ap (fun v=>exist CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.square_at z.1 v) mid @ h) end end).
Local Ltac gap mer e f :=
  let t:=type of e in let s:=type of f in
  lazymatch t with _ = ?tx => lazymatch s with _ = ?sx =>
    let x:=open_constr:(_ : C) in let y:=open_constr:(_ : C) in
    unify (mer x) tx; unify (mer y) sx;
    exact ({h:x=y & f=e @ ap mer h}) end end.
Local Ltac left_slots act :=
  let ty:=type of before in let mt:=type of mid in
  lazymatch ty with @equiv_fun _ _ (_ _ _ _ ?rm) _ = _ =>
    lazymatch mt with @equiv_fun _ _ (_ _ _ ?lm _) _ = _ =>act rm lm end end.
Local Ltac right_slots act :=
  let ty:=type of after in let mt:=type of mid in
  lazymatch ty with @equiv_fun _ _ (_ _ _ ?lm _) _ = _ =>
    lazymatch mt with @equiv_fun _ _ (_ _ _ _ ?rm) _ = _ =>act lm rm end end.
Definition left_seam:=ltac:(let k e f:=gap (@merid C) e f in left_slots k).
Definition right_seam:=ltac:(let op:=constr:(fun u:C=>(merid u)^) in
  let k e f:=gap op e f in right_slots k).
Definition glued (j:left_seam)(k:right_seam):=ltac:(
  let pb:=type of before in let pa:=type of after in let mz:=type of mid in let dz:=type of diagram in
  lazymatch pb with @equiv_fun _ _ (_ ?e0 ?f0 ?xl ?xb) ?pre = ?_b (ap _ ?u) =>
  idtac "incoming";
  lazymatch pa with @equiv_fun _ _ (_ ?e2 ?f2 ?ya ?yr) ?post = ?_a (ap _ ?v) =>
  idtac "outgoing";
  lazymatch mz with @equiv_fun _ _ (_ ?e1 ?f1 ?xm ?ym) ?cell = _ =>
  idtac "middle";
  lazymatch dz with @equiv_fun _ _ (_ ?dp ?dq _ _) ?z = _ =>
    let first:=constr:(shift_end merid e0 f0 xl xb u pre before j.1 xm j.2) in
    let last:=constr:(shift_start (fun t:C=>(merid t)^) e2 f2 ya yr v post after k.1 ym k.2) in
    exact (finish _ _ _ _ _ _ (u@j.1) (k.1^@v) dp dq e0 f0 e1 f1 e2 f2 xl xm ym yr
      pre cell post first last z diagram _ center_frame)
  end end end end).
End Phases.
End CDEulerActualPasting.
