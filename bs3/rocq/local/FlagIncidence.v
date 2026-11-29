From HoTT Require Import Basics Types HFiber Truncations Colimits.Pushout Colimits.Coeq.
Require BinaryOctahedral OctahedralAction RotationTorsors OctahedralOrbits OctahedralFrames.
Require Import TorsorCoordinates FlagCells SignedFlags.

Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module FlagIncidence.
Module OA := OctahedralAction.OctahedralAction.
Module R := RotationTorsors.RotationTorsors.
Module M := OctahedralOrbits.OctahedralOrbits.
Module W := OctahedralFrames.OctahedralFrames.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.

(** Given an endpoint of a coordinate axis, exactly one orientation of
    a chosen body diagonal has the same sign at that axis. *)
Definition on_face (d : M.diagonal) (v : OA.vertex) (j : OA.axis) : OA.vertex :=
  (j, if BinaryOctahedral.BinaryOctahedral.eqb (snd v) (M.positive d (fst v))
      then M.positive d j else negb (M.positive d j)).
Definition on_face_self (d : M.diagonal) (v : OA.vertex) : on_face d v (fst v) = v.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.each_vertex v. OA.enumerate_by M.all_diag_sound d. reflexivity. Qed.
Definition face_equivariant (r : R.rotation) (d : M.diagonal) (v : OA.vertex) (j : OA.axis) :
  on_face (M.act r d) (R.act r v) (R.act_axis r j) = R.act r (on_face d v j).
Proof.
  apply BinaryOctahedral.BinaryOctahedral.eqb_sound. pose (check := BinaryOctahedral.BinaryOctahedral.all_fin_sound 3). OA.enumerate_by check j. clear check.
  OA.each_vertex v. OA.enumerate_by M.all_diag_sound d. OA.enumerate_by R.all_rot_sound r.
  reflexivity.
Qed.

Definition face_vertex (T : R.base) (d : M.diagonals T) (v : R.vertices T) (j : R.axes T) : R.vertices T.
Proof.
  exists (fun t => on_face (d.1 t) (v.1 t) (j.1 t)). intros r t.
  rewrite (d.2 r t), (v.2 r t), (j.2 r t). apply face_equivariant.
Defined.
Definition face_section `{Funext} (T : R.base) (d : M.diagonals T) (v : R.vertices T)
  (j : R.axes T) : R.signs T j.
Proof. exists (face_vertex T d v j). apply path_sigma_hprop, path_forall. intro t. reflexivity. Defined.
Definition face_at_mark `{Funext} (T : R.base) (d : M.diagonals T) (i : R.axes T) (s : R.signs T i) :
  face_section T d s.1 i = s.
Proof.
  destruct s as [v p]. destruct p.
  apply path_sigma_hprop, path_sigma_hprop, path_forall. intro t. apply on_face_self.
Defined.

Definition corner {I : Type} {L : I -> Type} (i : I) (s : L i) : signed_axis_sphere I L :=
  pushl (@coeq _ _ (flag_src (signed_axis_presentation I L)) (flag_tgt (signed_axis_presentation I L)) (inl (i;s))).
Definition face_center {I : Type} {L : I -> Type} (f : forall i, L i) : signed_axis_sphere I L :=
  pushl (@coeq _ _ (flag_src (signed_axis_presentation I L)) (flag_tgt (signed_axis_presentation I L)) (inr (inr f))).
Definition corner_to_face {I : Type} {L : I -> Type} (i : I) (f : forall i, L i) :
  corner i (f i) = face_center f :=
  ap pushl (@cglue _ _ (flag_src (signed_axis_presentation I L)) (flag_tgt (signed_axis_presentation I L))
    (inr (inr (f,i)))).

(** This path is parametrized over the whole orbit of axis/diagonal
    flags, so it is compatible with all changes of rotation frame. *)
Definition interpolating_arc `{Univalence} (T : R.base) (i : R.axes T) (d : M.diagonals T)
  (s : R.signs T i) : corner i s = face_center (face_section T d s.1) :> W.sphere T :=
  ap (corner i) (face_at_mark T d i s)^ @ corner_to_face i (face_section T d s.1).
End FlagIncidence.
