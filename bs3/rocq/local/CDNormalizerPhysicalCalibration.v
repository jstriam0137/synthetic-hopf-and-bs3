(** Specialize the sign transport to the actual Euler sweep. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Spaces.Spheres.
Require CDNormalizerMotionCalibration CDNormalizerConeCoordinates.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerPhysicalCalibration.
Module M:=CDNormalizerMotionCalibration.CDNormalizerMotionCalibration.
Module U:=CDEulerUniformSquare.CDEulerUniformSquare.
Local Notation F g:=(functor_join g (functor_join g (idmap:Bool->Bool))) (only parsing).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Definition rebase {T:Type}{a b c d:T}{p:a=b}{q:c=d}{r:a=c}{s:b=d}
  {p' q' r' s'}(u:p=p')(v:q=q')(w:r=r')(e:s=s')(z:p@s=r@q):
  sq_GGGG u v w e (sq_path z)=sq_path ((u^ @@ e^) @ (z @ (w @@ v))).
Proof. destruct u,v,w,e. rewrite concat_1p,concat_p1. reflexivity. Defined.
Local Definition forward_mark (f g:Bool->Bool)(s:f=g)(i:Bool):
  ap (fun j:Bool->Bool=>F j (joinl i)) s^ @ zigzag (f i) i (@joinl Bool Bool i)=zigzag (g i) i (joinl i).
Proof. destruct s. apply concat_1p. Defined.
Local Definition mark_coherence (f:Bool->Bool)(s:f=negb)(i:Bool):
  M.move_mark f s i=forward_mark f negb s i.
Proof. revert f s. snapply paths_ind_r. reflexivity. Defined.
Section Actual.
Context `{Univalence}.
Let raw:Bool->Bool:=ltac:(let t:=type of (U.sweep Bool) in let t':=eval hnf in t in
  lazymatch t' with forall x,functor_join ?f _ x=_=>exact f end).
Let input:M.info raw:=ltac:(let t:=eval unfold U.sweep in (U.sweep Bool) in
  lazymatch t with fun x=>CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.sweep _ _ ?h _ x=>exact (h;fun i=>1) end).
Let sign:raw=negb:=U.R.origin_flip.
Definition literal_input:=transport M.info sign input.
Local Opaque CDNormalizerProjectivePoles.CDNormalizerProjectivePoles.left U.R.origin_flip U.R.square_sweep functor_join.
Local Definition pole_eq (i:Bool):M.pole raw sign input i=U.moved_pole Bool i.
Proof.
 unfold M.pole,U.moved_pole.
 unfold U.selected_pole.
 (* The elaborator expands the projective rotations when unifying the pole witness.
    Construct the full pole term before checking it against the goal. *)
 lazymatch goal with |- ?head @ _ = _=> let k:=constr:(ap (concat head) (mark_coherence raw sign i)) in exact k end.
Defined.
Local Definition north_eq:M.north raw sign input=U.at_north Bool.
Proof. unfold M.north,U.at_north. rewrite pole_eq. reflexivity. Defined.
Local Definition south_eq:M.south raw sign input=U.at_south Bool.
Proof. exact (ap (ap inverse) (pole_eq false)). Defined.
Local Definition native_profile (q:Q):U.native Bool q=M.profile raw sign input q.
Proof.
 symmetry. unfold M.profile,U.native.
 refine (ap011 (fun u v=>sq_GGGG u v _ _ _) north_eq south_eq @ _). apply rebase.
Defined.
Definition native (q:Q):U.native Bool q=CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.raw literal_input.1 literal_input.2 q.
Proof. exact (native_profile q @ M.signed raw sign input q). Defined.
End Actual.
End CDNormalizerPhysicalCalibration.
