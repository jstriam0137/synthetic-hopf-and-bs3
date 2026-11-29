(** Composition and cylinder comparison of readers presented by spans.

    A room may be an entire collage or section environment.  Its input
    projection is an equivalence, while its output observation is an
    arbitrary map.  Pullback composition retains both rooms and the
    equality matching the intermediate section; it discards no matching
    history.  A common refinement, or an actual cylinder over one,
    compares the resulting readers. *)

From HoTT Require Import Basics Types HFiber Limits.Pullback.
Unset Allow StrictProp.
Local Open Scope path_scope.

Record SectionReaderSpan (A B : Type) := {
  reader_room : Type;
  reader_input : reader_room <~> A;
  reader_output : reader_room -> B
}.
Arguments reader_room {A B} _.
Arguments reader_input {A B} _.
Arguments reader_output {A B} _ _.

Definition span_reader {A B : Type} (s : SectionReaderSpan A B) : A -> B
  := reader_output s o (reader_input s)^-1.

Definition span_reader_at_room {A B : Type} (s : SectionReaderSpan A B)
  (u : reader_room s)
  : span_reader s (reader_input s u) = reader_output s u
  := ap (reader_output s) (eissect (reader_input s) u).

(** Maps of complete rooms commute with their induced readers.  The
    input and output maps may be restrictions rather than equivalences. *)
Definition span_reader_naturality {A B A' B' : Type}
  (s : SectionReaderSpan A B) (t : SectionReaderSpan A' B')
  (input_map : A -> A') (output_map : B -> B')
  (room_map : reader_room s -> reader_room t)
  (input_square : reader_input t o room_map == input_map o reader_input s)
  (output_square : reader_output t o room_map == output_map o reader_output s)
  : span_reader t o input_map == output_map o span_reader s.
Proof.
  intro a.
  pose (u := (reader_input s)^-1 a).
  exact ((ap (span_reader t o input_map) (eisretr (reader_input s) a))^
    @ (ap (span_reader t) (input_square u))^
    @ span_reader_at_room t (room_map u)
    @ output_square u).
Defined.

Section Composition.
  Context {A B C : Type} (s : SectionReaderSpan A B)
    (t : SectionReaderSpan B C).

  Definition composed_reader_room : Type
    := Pullback (reader_output s) (reader_input t).

  Definition composed_room_first : composed_reader_room <~> reader_room s.
  Proof.
    refine (Build_Equiv _ _ (@pullback_pr1 _ _ _
      (reader_output s) (reader_input t)) _).
    refine (@isequiv_pr1_contr _ _ _); intro u.
    refine (contr_equiv' (hfiber (reader_input t) (reader_output s u)) _).
    exact (equiv_functor_sigma_id (fun v => equiv_path_inverse _ _)).
  Defined.

  Definition compose_reader_spans : SectionReaderSpan A C
    := {| reader_room := composed_reader_room;
          reader_input := reader_input s oE composed_room_first;
          reader_output := reader_output t o pullback_pr2 |}.

  Definition span_reader_composition (a : A)
    : span_reader compose_reader_spans a = span_reader t (span_reader s a).
  Proof.
    pose (u := (reader_input s)^-1 a).
    pose (v := (reader_input t)^-1 (reader_output s u)).
    pose (w := ((u; v; (eisretr (reader_input t) (reader_output s u))^)
      : composed_reader_room)).
    exact ((ap (span_reader compose_reader_spans)
      (eisretr (reader_input s) a))^
      @ span_reader_at_room compose_reader_spans w).
  Defined.
End Composition.

Section Refinement.
  Context {A B K : Type} (s t : SectionReaderSpan A B).
  Context (base : K <~> A).
  Context (left_room : K -> reader_room s)
    (right_room : K -> reader_room t).
  Context (left_input : reader_input s o left_room == base)
    (right_input : reader_input t o right_room == base).

  Definition span_refinement_left (k : K)
    : span_reader s (base k) = reader_output s (left_room k)
    := (ap (span_reader s) (left_input k))^
      @ span_reader_at_room s (left_room k).

  Definition span_refinement_right (k : K)
    : span_reader t (base k) = reader_output t (right_room k)
    := (ap (span_reader t) (right_input k))^
      @ span_reader_at_room t (right_room k).

  Definition compare_reader_spans
    (outputs : reader_output s o left_room == reader_output t o right_room)
    : span_reader s == span_reader t.
  Proof.
    intro a.
    exact ((ap (span_reader s) (eisretr base a))^
      @ span_refinement_left (base^-1 a)
      @ outputs (base^-1 a)
      @ (span_refinement_right (base^-1 a))^
      @ ap (span_reader t) (eisretr base a)).
  Defined.

  (** The input here is a filled cylinder in the output section type,
      with explicit endpoint comparisons.  It is not an associator or
      an equality between the two final readers. *)
  Definition compare_reader_spans_by_cylinder
    {I : Type} `{Contr I} (i0 i1 : I)
    (cylinder : K -> I -> B)
    (left_endpoint : forall k,
      reader_output s (left_room k) = cylinder k i0)
    (right_endpoint : forall k,
      reader_output t (right_room k) = cylinder k i1)
    : span_reader s == span_reader t
    := compare_reader_spans (fun k => left_endpoint k
      @ ap (cylinder k) (path_contr i0 i1)
      @ (right_endpoint k)^).
End Refinement.

Print Assumptions span_reader_composition.
Print Assumptions span_reader_naturality.
Print Assumptions compare_reader_spans_by_cylinder.
