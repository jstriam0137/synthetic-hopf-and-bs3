(** Repeated-variable laws for any H-space multiplication on a suspension.
    The adjustment at the unit changes only a unit path. *)
From HoTT Require Import Basics Types Pointed Homotopy.HSpace.Core Homotopy.Suspension.
Require Import OctonionicIdentities.SuspensionAssociators.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

Section SuspensionLaws.
  Context (Y : pType) (M : IsHSpace (psusp Y)).
  Local Existing Instance M.
  Local Notation m := (@hspace_op _ M).
  Local Notation e := (point (psusp Y)).
  Local Notation L := (@hspace_left_identity _ M).
  Local Notation R := (@hspace_right_identity _ M).

  Local Definition right_unit (x : psusp Y) : m x e = x :=
    ap (m x) ((R e)^ @ L e) @ R x.
  Local Lemma unit_coherence : L e = right_unit e.
  Proof.
    unfold right_unit. rewrite (ap_homotopic_id L).
    repeat rewrite concat_pp_p.
    rewrite (concat_p_Vp (L e)), concat_Vp, concat_p1.
    reflexivity.
  Qed.

  Definition flexible (x y : psusp Y) : m (m x y) x = m x (m y x) :=
    suspension_flexibility Y m L R x y.
  Definition alternative_left (x y : psusp Y) : m (m x x) y = m x (m x y) :=
    suspension_left_alternative Y m L right_unit unit_coherence x y.
  Definition alternative_right (x y : psusp Y) : m (m y x) x = m y (m x x) :=
    (suspension_left_alternative Y (fun a b => m b a) right_unit L
       unit_coherence^ x y)^.

  Definition moufang_left_unit (y z : psusp Y) :
    m (m e y) (m z e) = m e (m (m y z) e) :=
    ap011 m (L y) (R z) @ (R (m y z))^ @ (L (m (m y z) e))^.
  Definition moufang_middle_unit (x z : psusp Y) :
    m (m x e) (m z x) = m x (m (m e z) x) :=
    ap (fun b => m b (m z x)) (R x) @ (ap (fun b => m x (m b x)) (L z))^.
  Definition moufang_right_unit (x y : psusp Y) :
    m (m x y) (m e x) = m x (m (m y e) x) :=
    ap (m (m x y)) (L x) @ flexible x y @ (ap (fun b => m x (m b x)) (R y))^.
End SuspensionLaws.
