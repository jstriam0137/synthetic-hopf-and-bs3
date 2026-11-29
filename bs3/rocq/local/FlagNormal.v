From HoTT Require Import Basics Types Truncations Colimits.Pushout Colimits.Coeq.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Spaces.Finite Require Import Fin.
Require BinaryOctahedral OctahedralAction RotationTorsors OctahedralOrbits OctahedralFrames FlagIncidence.
Require Import FlagCells SignedFlags TorsorCoordinates.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module FlagNormal.
Module OA := OctahedralAction.OctahedralAction.
Module R := RotationTorsors.RotationTorsors.
Module M := OctahedralOrbits.OctahedralOrbits.
Module W := OctahedralFrames.OctahedralFrames.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.

(** Choose the orientation of the marked coordinate axis agreeing with
    the marked diagonal. Their cross product is independent of the
    pair of opposite representatives and points at an edge midpoint. *)
Local Definition cycle (i : OA.axis) := fst (OA.third_turn (i,true)).
Definition component (d : M.diagonal) (i j : OA.axis) : OA.vertex :=
  (j, if BinaryOctahedral.BinaryOctahedral.eqb j (cycle i)
      then negb (BinaryOctahedral.BinaryOctahedral.eqb (M.positive d i) (M.positive d (cycle j)))
      else BinaryOctahedral.BinaryOctahedral.eqb (M.positive d i) (M.positive d (cycle i))).
Local Definition check (r : R.rotation) (d : M.diagonal) (i j : OA.axis) :
  (if BinaryOctahedral.BinaryOctahedral.eqb j i then true else
    BinaryOctahedral.BinaryOctahedral.eqb (component (M.act r d) (R.act_axis r i) (R.act_axis r j)) (R.act r (component d i j)))=true.
Proof.
  pose (test := BinaryOctahedral.BinaryOctahedral.all_fin_sound 3).
  OA.enumerate_by test j. OA.enumerate_by test i. clear test.
  OA.enumerate_by M.all_diag_sound d. OA.enumerate_by R.all_rot_sound r.
  reflexivity.
Qed.
Definition component_equivariant (r : R.rotation) (d : M.diagonal) (i j : OA.axis) (diff : j<>i) :
  component (M.act r d) (R.act_axis r i) (R.act_axis r j) = R.act r (component d i j).
Proof.
  apply BinaryOctahedral.BinaryOctahedral.eqb_sound. pose proof (check r d i j) as h.
  generalize (idpath (BinaryOctahedral.BinaryOctahedral.eqb j i)). revert h. generalize (BinaryOctahedral.BinaryOctahedral.eqb j i) at 1 3.
  intros [] h q. 1: contradiction (diff (BinaryOctahedral.BinaryOctahedral.eqb_sound _ _ q)). exact h.
Defined.

Local Definition inverse_times (x : R.rotation) : R.compose (R.inverse x) x = R.identity.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.enumerate_by R.all_rot_sound x. reflexivity. Qed.

Local Definition labels_injective `{Funext} (T : R.base) (u : T.1.1) (i j : R.axes T) :
  i.1 u = j.1 u -> i=j.
Proof.
  destruct T as [T h]. revert u i j. strip_truncations. destruct h.
  intros u i j p. apply (equiv_inj R.axes_at_origin).
  refine (ap i.1 (inverse_times u)^ @ i.2 (R.inverse u) u @ _ @ (j.2 (R.inverse u) u)^ @ ap j.1 (inverse_times u)).
  exact (ap (R.act_axis (R.inverse u)) p).
Defined.

Definition normal_sign `{Funext} (T : R.base) (i : R.axes T) (d : M.diagonals T)
  (j : other_axis (R.axes T) i) : R.signs T j.1.
Proof.
  simple refine ((fun t => component (d.1 t) (i.1 t) (j.1.1 t);_);_).
  - intros r t. rewrite (d.2 r t), (i.2 r t), (j.1.2 r t).
    apply component_equivariant. exact (j.2 o labels_injective T t j.1 i).
  - apply path_sigma_hprop, path_forall. reflexivity.
Defined.

Definition oriented_normal `{Funext} (T : R.base) (i : R.axes T) (d : M.diagonals T) : W.sphere T :=
  pushl (@coeq _ _ (flag_src (signed_axis_presentation _ (R.signs T))) (flag_tgt (signed_axis_presentation _ (R.signs T)))
    (inr (inl (i;normal_sign T i d)))).
End FlagNormal.
