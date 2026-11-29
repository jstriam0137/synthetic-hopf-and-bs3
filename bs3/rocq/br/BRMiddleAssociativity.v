(** Associativity of the actual Buchholtz--Rijke quaternionic product
    when the middle input is in the complex circle. The two other
    quaternionic inputs are unrestricted. Each circle inclusion in
    the join contracts to a vertex of the opposite circle, so the unit
    laws already give a homotopy on this domain. Here the chosen homotopy
    comes from transferring the middle phase between two BR diagrams,
    with the original diamond and its four endpoint paths. *)
From HoTT Require Import Basics Types Pointed Homotopy.Suspension Homotopy.Join.Core
  Homotopy.HSpace.Core Homotopy.HSpaceS1 Homotopy.CayleyDickson Spaces.Spheres.
From Octonionic Require Import QuaternionicImaginaroid BRMiddleDiamond BRDiagrams
  BRPinnedDiagram JoinRec2Naturality.
Local Open Scope path_scope.

Local Notation C := (Sphere 1).
Local Notation J := (Join C C).
Definition relabel_left (s:br_diagram) (f g:C->C) : br_diagram.
Proof.
  refine (exist _ (fun k=>let '(t,(x,y)):=k in s.1
    (t, (match t with AC | AD=> f x | BC | BD=>g x end, y))) _).
  exact (fun a b c d=>s.2 (f a) (g b) c d).
Defined.
Definition relabel_right (s:br_diagram) (f g:C->C) : br_diagram.
Proof.
  refine (exist _ (fun k=>let '(t,(x,y)):=k in s.1
    (t, (x,match t with AC | BC=> f y | AD | BD=>g y end))) _).
  exact (fun a b c d=>s.2 a b (f c) (g d)).
Defined.

Section Middle.
  Context `{Univalence}.
  Local Notation m := sgop_s1.
  Local Notation j := (conjugate_susp (Sphere 0) (susp_neg Empty)).
  Local Notation mul := (@hspace_op (pjoin (psphere 1) (psphere 1)) quaternionic_join_product).
  Local Definition left_translation (v:C) : C<~>C :=
    @equiv_hspace_left_op (psphere 1) hspace_s1 v _.
  Local Definition right_translation (v:C) : C<~>C :=
    @equiv_hspace_right_op (psphere 1) hspace_s1 v _.
  Definition balanced_br_diagrams (v:C)
    : relabel_left packed_br_diagram (right_translation v) (left_translation v) =
      relabel_right packed_br_diagram (left_translation v) (left_translation (j v)).
  Proof.
    exact (descend_diagram _ _ _ _ (move_middle_corners v) (br_middle_square v)).
  Defined.

  Definition br_assoc_middle_complex (v:C) (x y:J)
    : mul (mul x (joinl v)) y = mul x (mul (joinl v) y).
  Proof.
    set (D := data_of_diagram packed_br_diagram).
    refine ((br_diagram_computes _ _)^ @ _ @ br_diagram_computes _ _).
    refine (evaluate_join2_precompose_l D (right_translation v) (left_translation v) x y
      @ _ @ (evaluate_join2_precompose_r D (left_translation v) (left_translation (j v)) x y)^).
    exact (ap (fun k=>evaluate_join2 (data_of_diagram k) x y) (balanced_br_diagrams v)).
  Defined.
End Middle.
