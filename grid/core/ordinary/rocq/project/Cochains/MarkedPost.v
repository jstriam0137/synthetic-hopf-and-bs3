(** Map the existing marked reader directly; avoid unfolding its raw span. *)
From HoTT Require Import Basics Types Limits.Pullback Homotopy.Suspension.
From SyntheticHopf Require Import Cochains.MarkedSeam Cochains.MarkedStage Cochains.SuspensionMeridians.
Unset Allow StrictProp.
Local Open Scope path_scope.

Section Post.
  Context {L R I L' R' I' : Type} (i : L -> I) (j : R -> I)
    (i' : L' -> I') (j' : R' -> I') (h : I -> I') (k : L -> L') (l : R -> R')
    (p : i' o k == h o i) (q : j' o l == h o j).
  Local Notation image := (functor_pullback i j i' j' h k l p q).
  Context {Z P : Type} (r : P -> Pullback i j) (e : (Z -> P) -> I)
    (c : forall x, e (fun _ => x) = i (r x).1).

  Definition mapped_marks_reads `{Funext} (f : Susp Z -> P)
    : image (read_marks i j (Build_marks i j Z P r e c) f)
      = read_marks i' j' (image_marks i j i' j' h k l p q r e c) f.
  Proof.
    refine (map_marks i j i' j' h k l p q (r _) (r _) (c _) (c _) _ @ _).
    exact (ap (glue_marked i' j' _ _ _ _) (ap_compose e h _)^).
  Defined.
End Post.

