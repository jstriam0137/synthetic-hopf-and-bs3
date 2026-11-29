From HoTT Require Import Basics Types Truncations Colimits.Coeq Colimits.Pushout.
From HoTT.Homotopy Require Import Join.
Require RotationTorsors OctahedralOrbits OctahedralFrames FlagIncidence AxisCharts FlagNormal.
Require Import FlagCells SignedFlags TorsorCoordinates.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module FlagMeridian.
Module R := RotationTorsors.RotationTorsors.
Module M := OctahedralOrbits.OctahedralOrbits.
Module W := OctahedralFrames.OctahedralFrames.
Module F := FlagIncidence.FlagIncidence.

Section Plane.
Context `{Univalence} (T:R.base) (i:R.axes T) (d:M.diagonals T).
Local Notation V := (R.signs T i).
Local Notation L := (R.signs T).
Local Notation P := (signed_axis_presentation (R.axes T) L).
Local Existing Instance AxisCharts.RotatingChart.axes_decidable.
Definition equator := Join V V.
Local Definition face_of (t : V) := F.face_section T d t.1.
Definition mixed_face (s t : V) (j : R.axes T) : L j :=
  match dec (j=i) with inl p => transport L p^ s | inr _ => face_of t j end.
Local Definition on_axis (s t : V) : mixed_face s t i = s.
Proof.
  unfold mixed_face. destruct (dec (i=i)) as [p|p]. 2: contradiction (p 1).
  exact (ap (fun q => transport L q^ s) (path_ishprop p idpath)).
Defined.
Local Definition off_axis (s t : V) (j : other_axis (R.axes T) i) :
  mixed_face s t j.1 = face_of t j.1.
Proof. unfold mixed_face. destruct (dec (j.1=i)) as [p|p]; [contradiction (j.2 p)|reflexivity]. Defined.
Local Definition matched (s : V) : mixed_face s s = face_of s.
Proof.
  apply path_forall. intro j. destruct (dec (j=i)) as [p|p].
  - destruct p^. exact (on_axis s s @ (F.face_at_mark T d i s)^).
  - exact (off_axis s s (j;p)).
Defined.

Local Definition edge_midpoint (u : forall j : other_axis (R.axes T) i, L j.1) : W.sphere T :=
  pushl (@coeq _ _ (flag_src P) (flag_tgt P) (inr (inl (i;u)))).
Local Definition radial_face (f : forall j, L j) :
  edge_midpoint (fun j => f j.1) = F.face_center f :=
  ap pushl (@cglue _ _ (flag_src P) (flag_tgt P) (inr (inl (f,i)))).
Definition side (t : V) := edge_midpoint (fun j => face_of t j.1).
Definition corner_to_mixed (s t : V) : F.corner i s = F.face_center (mixed_face s t) :=
  ap (F.corner i) (on_axis s t)^ @ F.corner_to_face i (mixed_face s t).
Definition side_to_mixed (s t : V) : side t = F.face_center (mixed_face s t) :=
  ap edge_midpoint (path_forall _ _ (off_axis s t))^ @ radial_face (mixed_face s t).
Definition along_side (s t : V) : F.corner i s = side t :=
  corner_to_mixed s t @ (side_to_mixed s t)^.
Definition signed_equator : equator -> W.sphere T := Join_rec (F.corner i) side along_side.
Definition signed_equator_edge (s t : V) : ap signed_equator (jglue s t)=
  corner_to_mixed s t @ (side_to_mixed s t)^ :=
  Join_rec_beta_jglue _ _ along_side s t.

Local Definition corner_face_natural (s : V) (f g : forall j, L j) (p:f i=s) (q:g i=s) (e:f=g) :
  (ap (F.corner i) p^ @ F.corner_to_face i f) @ ap (fun a => F.face_center a) e =
  ap (F.corner i) q^ @ F.corner_to_face i g.
Proof. destruct e. rewrite concat_p1, (path_ishprop p q). reflexivity. Defined.
Definition corner_to_diagonal (s : V) :
  corner_to_mixed s s @ ap (fun a => F.face_center a) (matched s) = F.interpolating_arc T i d s :=
  corner_face_natural s _ _ _ _ _.
Definition side_to_diagonal (t : V) : side t = F.face_center (face_of t) :=
  side_to_mixed t t @ ap (fun a => F.face_center a) (matched t).

(** Slide each second ray to the intervening diagonal face center. The
    signed incidence edge then goes precisely to the original flag arc. *)
Definition marked_equator : equator -> W.sphere T :=
  Join_rec (F.corner i) (fun t => F.face_center (face_of t))
    (fun s t => along_side s t @ side_to_diagonal t).
Definition marked_equator_incidence (s : V) :
  ap marked_equator (jglue s s) = F.interpolating_arc T i d s.
Proof.
  unfold marked_equator. rewrite Join_rec_beta_jglue. unfold along_side, side_to_diagonal.
  rewrite concat_pp_p, concat_V_pp. apply corner_to_diagonal.
Defined.
Definition signed_to_marked_equator : signed_equator == marked_equator.
Proof.
  snapply Join_ind_FlFr. 1: reflexivity. 1: exact side_to_diagonal.
  intros s t. unfold signed_equator, marked_equator. rewrite !Join_rec_beta_jglue, concat_1p. reflexivity.
Defined.
End Plane.
End FlagMeridian.

