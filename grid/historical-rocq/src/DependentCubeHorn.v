(** Fillers of a dependent cube with one prescribed face. The other five lifts and the base cube are fixed. *)
From HoTT Require Import Basics Types.
From HoTT.Cubical Require Import DPath PathSquare DPathSquare PathCube DPathCube.
From HoTT.Homotopy Require Import IdentitySystems.

Local Open Scope path_scope.

Section DependentCubeHorn.

Context {A : Type}
  {x000 x010 x100 x110 x001 x011 x101 x111 : A}
  {p0i0 : x000 = x010} {p1i0 : x100 = x110}
  {pi00 : x000 = x100} {pi10 : x010 = x110}
  {p0i1 : x001 = x011} {p1i1 : x101 = x111}
  {pi01 : x001 = x101} {pi11 : x011 = x111}
  {p00i : x000 = x001} {p01i : x010 = x011}
  {p10i : x100 = x101} {p11i : x110 = x111}
  {s0ii : PathSquare p0i0 p0i1 p00i p01i}
  {s1ii : PathSquare p1i0 p1i1 p10i p11i}
  {sii0 : PathSquare p0i0 p1i0 pi00 pi10}
  {sii1 : PathSquare p0i1 p1i1 pi01 pi11}
  {si0i : PathSquare p00i p10i pi00 pi01}
  {si1i : PathSquare p01i p11i pi10 pi11}
  (c : PathCube s0ii s1ii sii0 sii1 si0i si1i)
  (P : A -> Type)
  {y000 : P x000} {y010 : P x010} {y100 : P x100} {y110 : P x110}
  {y001 : P x001} {y011 : P x011} {y101 : P x101} {y111 : P x111}
  {q0i0 : DPath P p0i0 y000 y010} {q1i0 : DPath P p1i0 y100 y110}
  {qi00 : DPath P pi00 y000 y100} {qi10 : DPath P pi10 y010 y110}
  {q0i1 : DPath P p0i1 y001 y011} {q1i1 : DPath P p1i1 y101 y111}
  {qi01 : DPath P pi01 y001 y101} {qi11 : DPath P pi11 y011 y111}
  {q00i : DPath P p00i y000 y001} {q01i : DPath P p01i y010 y011}
  {q10i : DPath P p10i y100 y101} {q11i : DPath P p11i y110 y111}
  (t0ii : DPathSquare P s0ii q0i0 q0i1 q00i q01i)
  (tii0 : DPathSquare P sii0 q0i0 q1i0 qi00 qi10)
  (tii1 : DPathSquare P sii1 q0i1 q1i1 qi01 qi11)
  (ti0i : DPathSquare P si0i q00i q10i qi00 qi01)
  (ti1i : DPathSquare P si1i q01i q11i qi10 qi11).

Definition dcube_derived_right_face :=
  (dc_fill_right c t0ii tii0 tii1 ti0i ti1i).1.

Definition dcube_derived_right_filler
  : DPathCube P c t0ii dcube_derived_right_face tii0 tii1 ti0i ti1i :=
  (dc_fill_right c t0ii tii0 tii1 ti0i ti1i).2.

Definition dcube_fill_from_derived_right
  (selected : DPathSquare P s1ii q1i0 q1i1 q10i q11i)
  (comparison : dcube_derived_right_face = selected)
  : DPathCube P c t0ii selected tii0 tii1 ti0i ti1i :=
  transport
    (fun r => DPathCube P c t0ii r tii0 tii1 ti0i ti1i)
    comparison dcube_derived_right_filler.

Definition dcube_right_filler
  (right : DPathSquare P s1ii q1i0 q1i1 q10i q11i) : Type :=
  DPathCube P c t0ii right tii0 tii1 ti0i ti1i.

Definition contr_dcube_right_fillers
  : Contr {right : DPathSquare P s1ii q1i0 q1i1 q10i q11i &
      dcube_right_filler right}.
Proof.
  refine (Build_Contr _
    (dcube_derived_right_face;
     dcube_derived_right_filler) _).
  intros [right filler].
  unfold dcube_right_filler,
    dcube_derived_right_face, dcube_derived_right_filler in *.
  destruct c.
  cbn in filler |- *.
  destruct filler.
  reflexivity.
Defined.

Definition equiv_dcube_right_filler
  (right : DPathSquare P s1ii q1i0 q1i1 q10i q11i)
  : (dcube_derived_right_face = right)
      <~> dcube_right_filler right.
Proof.
  exact (@equiv_transport_identitysystem
    (DPathSquare P s1ii q1i0 q1i1 q10i q11i)
    (dcube_derived_right_face)
    dcube_right_filler
    (dcube_derived_right_filler)
    (@identitysystem_contr_sigma
      (DPathSquare P s1ii q1i0 q1i1 q10i q11i)
      (dcube_derived_right_face)
      dcube_right_filler
      (dcube_derived_right_filler)
      contr_dcube_right_fillers)
    right).
Defined.

Definition equiv_dcube_right_filler_beta
  (right : DPathSquare P s1ii q1i0 q1i1 q10i q11i)
  : @equiv_fun _ _ (equiv_dcube_right_filler right)
    = dcube_fill_from_derived_right right := 1.

End DependentCubeHorn.
