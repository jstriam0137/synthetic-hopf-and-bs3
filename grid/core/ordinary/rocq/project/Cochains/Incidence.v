(** Ordinary HoTT reflection of decidable incidence.
    Raw witnesses need not be propositions: only the reflected verdict is.
    All equalities below are paths, not extra conversion rules. *)
From HoTT Require Import Basics Types.
Unset Allow StrictProp.

Definition incidence_verdict {P : Type} (decision : Decidable P) : Type :=
  match decision with inl _ => Unit | inr _ => Empty end.

Definition incidence_verdict_hprop {P : Type} (decision : Decidable P)
  : IsHProp (incidence_verdict decision).
Proof. destruct decision; exact _. Defined.

Definition incidence_mark {P : Type} (decision : Decidable P)
  : P -> incidence_verdict decision.
Proof.
  destruct decision as [p|no].
  - exact (fun _ => tt).
  - exact no.
Defined.

Definition incidence_read {P : Type} (decision : Decidable P)
  : incidence_verdict decision -> P.
Proof.
  destruct decision as [p|no].
  - exact (fun _ => p).
  - exact Empty_rec.
Defined.

Definition incidence_mark_read {P : Type} (decision : Decidable P)
  (u : incidence_verdict decision)
  : incidence_mark decision (incidence_read decision u) = u.
Proof. destruct decision as [p|no]; destruct u; reflexivity. Defined.

Definition incidence_read_mark {P : Type} `{IsHProp P}
  (decision : Decidable P) (p : P)
  : incidence_read decision (incidence_mark decision p) = p.
Proof. apply path_ishprop. Defined.

Definition incidence_equiv_hprop {P : Type} `{IsHProp P}
  (decision : Decidable P) : incidence_verdict decision <~> P :=
  equiv_adjointify (incidence_read decision) (incidence_mark decision)
    (incidence_read_mark decision) (incidence_mark_read decision).

Definition incidence_map {P Q : Type} (dp : Decidable P) (dq : Decidable Q)
  (f : P -> Q) : incidence_verdict dp -> incidence_verdict dq :=
  fun p => incidence_mark dq (f (incidence_read dp p)).

Definition incidence_map_path `{Funext} {P Q : Type}
  (dp : Decidable P) (dq : Decidable Q)
  (f g : incidence_verdict dp -> incidence_verdict dq) : f = g.
Proof.
  apply path_forall. intro p.
  exact (@path_ishprop _ (incidence_verdict_hprop dq) _ _).
Defined.

Definition incidence_map_identity `{Funext} {P : Type} (dp : Decidable P)
  : incidence_map dp dp idmap = idmap := incidence_map_path dp dp _ _.

Definition incidence_map_composition `{Funext} {P Q R : Type}
  (dp : Decidable P) (dq : Decidable Q) (dr : Decidable R)
  (f : P -> Q) (g : Q -> R)
  : incidence_map dp dr (fun p => g (f p)) =
    (fun p => incidence_map dq dr g (incidence_map dp dq f p)) :=
  incidence_map_path dp dr _ _.
