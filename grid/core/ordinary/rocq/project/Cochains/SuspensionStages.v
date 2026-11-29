(** Suspension descent with ordinary cover paths. Marked pullbacks retain
    all overlap histories when comparing two stages. *)
From HoTT Require Import Basics Types Limits.Pullback Homotopy.Suspension.
From SyntheticHopf Require Import Cochains.RegionCovers Cochains.CoverMaps
  Cochains.SuspensionDescent Cochains.SuspensionMeridians Cochains.MarkedSeam Cochains.MarkedStage.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
(* This consumer uses the fixed Type0 cochain backend. Keeping its record
   monomorphic avoids irrelevant universe parameters on the same stage. *)
Local Unset Universe Polymorphism.

Section Stages.
  Context `{Funext} {C : Type0} (proper inclusive : C -> C -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : C -> nat)
    (ident : forall p, inclusive p p) (X : Type0).
  Local Notation Reg := (DecidableRegion inclusive).
  Local Notation sec U := (region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank X U : Type0).
  Local Definition res {U V : Reg} (j : region_inclusion U V) : sec V -> sec U :=
    restrict_region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank X j.
  Local Notation sq := (cover_square@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank X).
  Local Notation pb := (cover_pullback@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank ident X).
  Local Notation l W := (res (cover_lu W)).
  Local Notation r W := (res (cover_ru W)).
  Local Notation i W := (res (cover_il W)).
  Local Notation j W := (res (cover_ir W)).

  Record SuspensionStage {U : Reg} (W : BinaryRegionCover U) (Z P : Type0) : Type0 := {
    stage_reference : P -> sec U;
    stage_left_equiv : IsEquiv (l W o stage_reference);
    stage_right_equiv : IsEquiv (r W o stage_reference);
    stage_equator : (Z -> P) <~> sec (cover_overlap W);
    stage_constant : forall p, stage_equator (fun _ => p) = i W (l W (stage_reference p))
  }.
  Arguments stage_reference {_ _ _ _} _ _.
  Arguments stage_left_equiv {_ _ _ _} _.
  Arguments stage_right_equiv {_ _ _ _} _.
  Arguments stage_equator {_ _ _ _} _.
  Arguments stage_constant {_ _ _ _} _ _.

  Definition equiv_suspension_sections {U : Reg} {W : BinaryRegionCover U} {Z P}
    (G : SuspensionStage W Z P) : (Susp@{Set} Z -> P) <~> sec U :=
    suspension_descent_model (l W) (r W) (i W) (j W) (sq W) (pb W)
      (stage_reference G) (stage_left_equiv G) (stage_right_equiv G)
      (stage_equator G) (stage_constant G).

  Definition stage_marks {U : Reg} {W : BinaryRegionCover U} {Z P}
    (G : SuspensionStage W Z P) : marks@{Set Set Set Set Set Set} (i W) (j W) Z P :=
    Build_marks (i W) (j W) Z P (pullback_corec@{Set Set Set Set Set} (sq W) o stage_reference G)
      (stage_equator G) (stage_constant G).

  Definition stage_reads {U : Reg} {W : BinaryRegionCover U} {Z P}
    (G : SuspensionStage W Z P) (f : Susp@{Set} Z -> P) :
    pullback_corec@{Set Set Set Set Set} (sq W) (equiv_suspension_sections G f) =
      read_marks (i W) (j W) (stage_marks G) f.
  Proof.
    refine (eisretr (equiv_ispullback@{Set Set Set Set Set Set} (sq W) (pb W)) _ @ _).
    exact (chart_marks (i W) (j W)
      (pullback_corec@{Set Set Set Set Set} (sq W) (stage_reference G (f North)))
      (pullback_corec@{Set Set Set Set Set} (sq W) (stage_reference G (f South)))
      (stage_constant G (f North)) (stage_constant G (f South)) _).
  Defined.

  Context {U V : Reg} (c : BinaryRegionCover U) (d : BinaryRegionCover V)
    (inside : region_inclusion V U)
    (on_l : region_inclusion (cover_left d) (cover_left c))
    (on_r : region_inclusion (cover_right d) (cover_right c))
    (on_i : region_inclusion (cover_overlap d) (cover_overlap c)).
  Local Notation image := (cover_map proper inclusive weaken rank X c d on_l on_r on_i).
  Local Notation left_path := (cover_left_natural proper inclusive weaken rank X c d on_l on_i).
  Local Notation right_path := (cover_right_natural proper inclusive weaken rank X c d on_r on_i).
  Context {Z P Q : Type0} (G : SuspensionStage c Z P) (K : SuspensionStage d Z Q)
    (a : P -> Q) (ends : forall p, res inside (stage_reference G p) = stage_reference K (a p)).

  Definition stage_image_marks : marks@{Set Set Set Set Set Set} (i d) (j d) Z P :=
    image_marks@{Set Set Set Set Set Set Set Set Set Set} (i c) (j c) (i d) (j d) (res on_i) (res on_l) (res on_r)
      left_path right_path (pullback_corec@{Set Set Set Set Set} (sq c) o stage_reference G)
      (stage_equator G) (stage_constant G).

  Definition stage_end_path (p : P) :
    marked_end@{Set Set Set Set Set Set} (i d) (j d) Z P stage_image_marks p =
      marked_end@{Set Set Set Set Set Set} (i d) (j d) Z Q (stage_marks K) (a p) :=
    cover_map_natural proper inclusive weaken rank X c d inside on_l on_r on_i
      (stage_reference G p) @ ap (pullback_corec@{Set Set Set Set Set} (sq d)) (ends p).

  Definition stage_constant_value p :=
    marked_value@{Set Set Set Set Set Set Set Set} (i d) (j d) stage_image_marks (stage_marks K)
      a stage_end_path p.

  Definition stage_natural
    (w : forall t, res on_i (stage_equator G t) = stage_equator K (a o t))
    (wc : forall p, w (fun _ => p) = stage_constant_value p)
    (f : Susp@{Set} Z -> P) :
    res inside (equiv_suspension_sections G f) = equiv_suspension_sections K (a o f).
  Proof.
    apply (equiv_inj (equiv_ispullback@{Set Set Set Set Set Set} (sq d) (pb d))).
    refine ((cover_map_natural proper inclusive weaken rank X
      c d inside on_l on_r on_i (equiv_suspension_sections G f))^ @ _).
    refine (ap image (eisretr (equiv_ispullback@{Set Set Set Set Set Set} (sq c) (pb c)) _) @ _).
    refine (image_reads (i c) (j c) (i d) (j d) (res on_i) (res on_l) (res on_r)
      left_path right_path (pullback_corec@{Set Set Set Set Set} (sq c) o stage_reference G)
      (stage_equator G) (stage_constant G) f @ _).
    refine (marked_stage_natural@{Set Set Set Set Set Set Set Set Set Set} (i d) (j d) stage_image_marks
      (stage_marks K) a stage_end_path w wc f @ _).
    exact (stage_reads K (a o f))^.
  Defined.
End Stages.

