(** The existing certificate-based cochains give ordinary HoTT restriction
    laws at the full height needed by the product/box construction.
    No strict incidence universe or proof-irrelevance rule is used. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore.
Unset Allow StrictProp.

Section ExtraStages.
  Context {Cell : Type0} (proper inclusive : Cell -> Cell -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : Cell -> nat).
  Local Notation Reg := (Cell -> Type0).
  Local Notation bd := (proper_region proper).

  Definition cochain16 (U : Reg) (X : Type0) :=
    { s : cochain15 proper inclusive weaken rank U X &
      forall p, rank p = 15%nat -> forall u : certificate inclusive U p,
      { x : X & res15 proper inclusive weaken rank
        (include_faces proper inclusive weaken u) s =
        const15 proper inclusive weaken rank (bd p) x } }.
  Definition res16 {U V : Reg} (j : forall q, U q -> V q) {X : Type0}
    (s : cochain16 V X) : cochain16 U X :=
    (res15 proper inclusive weaken rank j s.1;
      fun p h u => s.2 p h (map_certificate inclusive j u)).
  Definition const16 (U : Reg) {X : Type0} (x : X) : cochain16 U X :=
    (const15 proper inclusive weaken rank U x;
      fun p h u => @exist X (fun y =>
        const15 proper inclusive weaken rank (bd p) x =
        const15 proper inclusive weaken rank (bd p) y) x idpath).

  Definition cochain17 (U : Reg) (X : Type0) :=
    { s : cochain16 U X &
      forall p, rank p = 16%nat -> forall u : certificate inclusive U p,
      { x : X & res16 (include_faces proper inclusive weaken u) s =
        const16 (bd p) x } }.
  Definition res17 {U V : Reg} (j : forall q, U q -> V q) {X : Type0}
    (s : cochain17 V X) : cochain17 U X :=
    (res16 j s.1; fun p h u => s.2 p h (map_certificate inclusive j u)).
  Definition const17 (U : Reg) {X : Type0} (x : X) : cochain17 U X :=
    (const16 U x; fun p h u => @exist X
      (fun y => const16 (bd p) x = const16 (bd p) y) x idpath).
End ExtraStages.

Section Restriction.
  Context {Cell : Type0} (proper inclusive : Cell -> Cell -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : Cell -> nat).
  Context {U V W : Cell -> Type0}
    (f : forall p, U p -> V p) (g : forall p, V p -> W p).

  Definition restriction_composition17 {X : Type0}
    (s : cochain17 proper inclusive weaken rank W X) :
    @res17 Cell proper inclusive weaken rank U V f X
      (@res17 Cell proper inclusive weaken rank V W g X s) =
    @res17 Cell proper inclusive weaken rank U W (fun p u => g p (f p u)) X s
    := idpath.

  Definition restriction_constant17 {X : Type0} (x : X) :
    @res17 Cell proper inclusive weaken rank U V f X
      (@const17 Cell proper inclusive weaken rank V X x) =
    @const17 Cell proper inclusive weaken rank U X x := idpath.
End Restriction.


