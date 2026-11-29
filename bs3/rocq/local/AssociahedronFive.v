From HoTT Require Import Basics Types Pointed.
Require BracketingCoherence.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Module AssociahedronFive.
Import BracketingCoherence.BracketingCoherence.

(** The vertices of the three-dimensional associahedron are the 14
    bracketings of a through e. Each rI_J below rotates once, within the
    context shown by [before] or [after]. Routes go from the fully
    right-associated bracketing to the fully left-associated bracketing. *)
Local Infix "•" := branch (at level 20).
Local Notation a := (leaf 0%nat).
Local Notation b := (leaf 1%nat).
Local Notation c := (leaf 2%nat).
Local Notation d := (leaf 3%nat).
Local Notation e := (leaf 4%nat).
Local Definition v0 := (a • (b • (c • (d • e)))).
Local Definition v1 := (a • (b • ((c • d) • e))).
Local Definition v2 := (a • ((b • c) • (d • e))).
Local Definition v3 := (a • ((b • (c • d)) • e)).
Local Definition v4 := (a • (((b • c) • d) • e)).
Local Definition v5 := ((a • b) • (c • (d • e))).
Local Definition v6 := ((a • b) • ((c • d) • e)).
Local Definition v7 := ((a • (b • c)) • (d • e)).
Local Definition v8 := (((a • b) • c) • (d • e)).
Local Definition v9 := ((a • (b • (c • d))) • e).
Local Definition v10 := ((a • ((b • c) • d)) • e).
Local Definition v11 := (((a • b) • (c • d)) • e).
Local Definition v12 := (((a • (b • c)) • d) • e).
Local Definition v13 := ((((a • b) • c) • d) • e).
Local Definition r0_5 : route v0 v5 :=
  (rotate a b (c • (d • e))).
Local Definition r0_2 : route v0 v2 :=
  (before a (rotate b c (d • e))).
Local Definition r0_1 : route v0 v1 :=
  (before a (before b (rotate c d e))).
Local Definition r1_6 : route v1 v6 :=
  (rotate a b ((c • d) • e)).
Local Definition r1_3 : route v1 v3 :=
  (before a (rotate b (c • d) e)).
Local Definition r2_7 : route v2 v7 :=
  (rotate a (b • c) (d • e)).
Local Definition r2_4 : route v2 v4 :=
  (before a (rotate (b • c) d e)).
Local Definition r3_9 : route v3 v9 :=
  (rotate a (b • (c • d)) e).
Local Definition r3_4 : route v3 v4 :=
  (before a (after e (rotate b c d))).
Local Definition r4_10 : route v4 v10 :=
  (rotate a ((b • c) • d) e).
Local Definition r5_8 : route v5 v8 :=
  (rotate (a • b) c (d • e)).
Local Definition r5_6 : route v5 v6 :=
  (before (a • b) (rotate c d e)).
Local Definition r6_11 : route v6 v11 :=
  (rotate (a • b) (c • d) e).
Local Definition r7_12 : route v7 v12 :=
  (rotate (a • (b • c)) d e).
Local Definition r7_8 : route v7 v8 :=
  (after (d • e) (rotate a b c)).
Local Definition r8_13 : route v8 v13 :=
  (rotate ((a • b) • c) d e).
Local Definition r9_11 : route v9 v11 :=
  (after e (rotate a b (c • d))).
Local Definition r9_10 : route v9 v10 :=
  (after e (before a (rotate b c d))).
Local Definition r10_12 : route v10 v12 :=
  (after e (rotate a (b • c) d)).
Local Definition r11_13 : route v11 v13 :=
  (after e (rotate (a • b) c d)).
Local Definition r12_13 : route v12 v13 :=
  (after e (after d (rotate a b c))).

Definition route0 : route v0 v13 := (then_move r0_5 (then_move r5_8 r8_13)).
Definition route1 : route v0 v13 := (then_move r0_5 (then_move r5_6 (then_move r6_11 r11_13))).
Definition route2 : route v0 v13 := (then_move r0_2 (then_move r2_7 (then_move r7_12 r12_13))).
Definition route3 : route v0 v13 := (then_move r0_2 (then_move r2_7 (then_move r7_8 r8_13))).
Definition route4 : route v0 v13 := (then_move r0_2 (then_move r2_4 (then_move r4_10 (then_move r10_12 r12_13)))).
Definition route5 : route v0 v13 := (then_move r0_1 (then_move r1_6 (then_move r6_11 r11_13))).
Definition route6 : route v0 v13 := (then_move r0_1 (then_move r1_3 (then_move r3_9 (then_move r9_11 r11_13)))).
Definition route7 : route v0 v13 := (then_move r0_1 (then_move r1_3 (then_move r3_9 (then_move r9_10 (then_move r10_12 r12_13))))).
Definition route8 : route v0 v13 := (then_move r0_1 (then_move r1_3 (then_move r3_4 (then_move r4_10 (then_move r10_12 r12_13))))).

Section Boundary.
Context {X:Type}{x0 x1 x2 x3 x4 x5:X}
  (p:x0=x1)(q:x1=x2)(r:x2=x3)(s:x3=x4)(t:x4=x5).

Local Definition vertices (n:nat) : X :=
  match n with O=>x0 | S O=>x1 | S (S O)=>x2 | S (S (S O))=>x3
  | S (S (S (S O)))=>x4 | _=>x5 end.
Local Definition edge (n:nat) : vertices n=vertices (S n) :=
  match n as i return vertices i=vertices (S i) with
  | O=>p | S O=>q | S (S O)=>r | S (S (S O))=>s
  | S (S (S (S O)))=>t | S (S (S (S (S _))))=>1 end.
Local Definition word : string x0 := (vertices;(1,edge)).
Definition reading (d:route v0 v13) := travel x0 d word.
End Boundary.

Section Faces.
Context {X:Type}{x0 x1 x2 x3 x4 x5:X}
  (p:x0=x1)(q:x1=x2)(r:x2=x3)(s:x3=x4)(t:x4=x5).
Local Notation "'read' d" := (reading p q r s t d) (at level 10, only parsing).

(** Each comparison changes one boundary face, keeping the surrounding
    rotations fixed.  The comments give the two local paths through that
    face, in the vertex numbering of the displayed trees.  Path induction
    chooses the face with reflexive value on five identity inputs. *)
(* 0 → 2 → 7 → 8 and 0 → 5 → 8. *)
Definition pentagon0_3 : read route0 = read route3.
Proof. destruct p,q,r,s,t. reflexivity. Defined.
(* 7 → 8 → 13 and 7 → 12 → 13. *)
Definition square3_2 : read route3 = read route2.
Proof. destruct p,q,r,s,t. reflexivity. Defined.
(* 2 → 4 → 10 → 12 and 2 → 7 → 12. *)
Definition pentagon2_4 : read route2 = read route4.
Proof. destruct p,q,r,s,t. reflexivity. Defined.
(* 0 → 1 → 3 → 4 and 0 → 2 → 4. *)
Definition pentagon4_8 : read route4 = read route8.
Proof. destruct p,q,r,s,t. reflexivity. Defined.
(* 5 → 6 → 11 → 13 and 5 → 8 → 13. *)
Definition pentagon0_1 : read route0 = read route1.
Proof. destruct p,q,r,s,t. reflexivity. Defined.
(* 0 → 1 → 6 and 0 → 5 → 6. *)
Definition square1_5 : read route1 = read route5.
Proof. destruct p,q,r,s,t. reflexivity. Defined.
(* 1 → 3 → 9 → 11 and 1 → 6 → 11. *)
Definition pentagon5_6 : read route5 = read route6.
Proof. destruct p,q,r,s,t. reflexivity. Defined.
(* 9 → 10 → 12 → 13 and 9 → 11 → 13. *)
Definition pentagon6_7 : read route6 = read route7.
Proof. destruct p,q,r,s,t. reflexivity. Defined.
(* 3 → 4 → 10 and 3 → 9 → 10. *)
Definition square7_8 : read route7 = read route8.
Proof. destruct p,q,r,s,t. reflexivity. Defined.

End Faces.
Section Surfaces.
Context {X:Type}{x0 x1 x2 x3 x4 x5:X}
  (p:x0=x1)(q:x1=x2)(r:x2=x3)(s:x3=x4)(t:x4=x5).
Definition four_faces := ((pentagon0_3 p q r s t @ square3_2 p q r s t)
  @ pentagon2_4 p q r s t) @ pentagon4_8 p q r s t.
Definition five_faces := (((pentagon0_1 p q r s t @ square1_5 p q r s t)
  @ pentagon5_6 p q r s t) @ pentagon6_7 p q r s t) @ square7_8 p q r s t.
End Surfaces.

(** These two surfaces share their boundary and together use all six
    pentagons and all three squares of the five-factor associahedron. *)
Definition associahedron {X:Type}{x0 x1 x2 x3 x4 x5:X}
  (p:x0=x1)(q:x1=x2)(r:x2=x3)(s:x3=x4)(t:x4=x5) :
  four_faces p q r s t = five_faces p q r s t.
Proof. destruct p,q,r,s,t. reflexivity. Defined.

Definition loop_associahedron {A B:pType}(e:A <~>* loops B)(u v w y z:A) :
  four_faces (e u) (e v) (e w) (e y) (e z) =
  five_faces (e u) (e v) (e w) (e y) (e z) :=
  associahedron (e u) (e v) (e w) (e y) (e z).
End AssociahedronFive.

