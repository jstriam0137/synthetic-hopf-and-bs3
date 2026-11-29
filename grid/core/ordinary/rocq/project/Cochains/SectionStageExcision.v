(** Generated uniform successor proof; all incidence lives in ordinary Type. *)
From HoTT Require Import Basics Types Limits.Pullback.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore
  Cochains.SectionRestriction Cochains.Regions Cochains.SectionPullback Cochains.FieldDescent Cochains.FieldReindexing.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Layers.
  Context `{Funext} {Cell : Type0} (proper inclusive : Cell -> Cell -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : Cell -> nat) (X : Type0).

  Local Notation Cells := (Cell -> Type0).
  Local Notation cert := (certificate inclusive).
  Local Notation below := (proper_region proper).
  Local Notation face u := (include_faces proper inclusive weaken u).
  Local Notation change_index V U j p := (@map_certificate Cell inclusive V U j p).

  (** A layer repeats the same dependent boundary field at one grade. *)
  Local Definition layer_fields (n : nat) (U : Cells) (field : forall p, cert U p -> Type) :=
    forall p, rank p = n -> forall u, field p u.

  Section Layer0.
    Local Notation sections U := (cochain0 U X).
    Local Notation cut V U j a := (@res0 Cell V U j X a).
    Local Notation constant U := (@const0 Cell U X).
    Local Definition boundary0 (U : Cells) (a : sections U) p (u : cert U p) :=
      {x : X & cut (below p) U (face u) a = constant (below p) x}.
    Definition section_extension_layer0 (U : Cells) (a : sections U) :=
      layer_fields 0%nat U (boundary0 U a).

    Context {V U : Cells} {alpha beta : forall p, V p -> U p} (e : alpha = beta).
    Local Notation layer := section_extension_layer0.
    Local Notation "'with_layer' f a" :=
      (f (fun p => rank p = 0%nat) (cert U) (cert V) (boundary0 U a)
        (fun j p => change_index V U j p) (fun j => cut V U j a)
        (layer V) (fun j s => s) alpha beta e) (at level 10, f at level 0, a at level 0).
    Definition section_extension_layer_path0 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section a) s.
    Definition section_extension_layer_transport0 (a : sections U) (s : layer V (cut V U alpha a)) :=
      (with_layer reindex_pointwise a) s.
    Definition section_extension_layer_factor0 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section_factor a) s @ ap (concat _) (ap_idmap _).
    Definition section_extension_layer_total0 (a : sections U) (s : layer U a) :=
      (with_layer reindex_sigma a) s.
  End Layer0.

  Section Layer1.
    Local Notation sections U := (cochain1 proper inclusive weaken rank U X).
    Local Notation cut V U j a := (@res1 Cell proper inclusive weaken rank V U j X a).
    Local Notation constant U := (@const1 Cell proper inclusive weaken rank U X).
    Local Definition boundary1 (U : Cells) (a : sections U) p (u : cert U p) :=
      {x : X & cut (below p) U (face u) a = constant (below p) x}.
    Definition section_extension_layer1 (U : Cells) (a : sections U) :=
      layer_fields 1%nat U (boundary1 U a).

    Context {V U : Cells} {alpha beta : forall p, V p -> U p} (e : alpha = beta).
    Local Notation layer := section_extension_layer1.
    Local Notation "'with_layer' f a" :=
      (f (fun p => rank p = 1%nat) (cert U) (cert V) (boundary1 U a)
        (fun j p => change_index V U j p) (fun j => cut V U j a)
        (layer V) (fun j s => s) alpha beta e) (at level 10, f at level 0, a at level 0).
    Definition section_extension_layer_path1 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section a) s.
    Definition section_extension_layer_transport1 (a : sections U) (s : layer V (cut V U alpha a)) :=
      (with_layer reindex_pointwise a) s.
    Definition section_extension_layer_factor1 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section_factor a) s @ ap (concat _) (ap_idmap _).
    Definition section_extension_layer_total1 (a : sections U) (s : layer U a) :=
      (with_layer reindex_sigma a) s.
  End Layer1.

  Section Layer2.
    Local Notation sections U := (cochain2 proper inclusive weaken rank U X).
    Local Notation cut V U j a := (@res2 Cell proper inclusive weaken rank V U j X a).
    Local Notation constant U := (@const2 Cell proper inclusive weaken rank U X).
    Local Definition boundary2 (U : Cells) (a : sections U) p (u : cert U p) :=
      {x : X & cut (below p) U (face u) a = constant (below p) x}.
    Definition section_extension_layer2 (U : Cells) (a : sections U) :=
      layer_fields 2%nat U (boundary2 U a).

    Context {V U : Cells} {alpha beta : forall p, V p -> U p} (e : alpha = beta).
    Local Notation layer := section_extension_layer2.
    Local Notation "'with_layer' f a" :=
      (f (fun p => rank p = 2%nat) (cert U) (cert V) (boundary2 U a)
        (fun j p => change_index V U j p) (fun j => cut V U j a)
        (layer V) (fun j s => s) alpha beta e) (at level 10, f at level 0, a at level 0).
    Definition section_extension_layer_path2 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section a) s.
    Definition section_extension_layer_transport2 (a : sections U) (s : layer V (cut V U alpha a)) :=
      (with_layer reindex_pointwise a) s.
    Definition section_extension_layer_factor2 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section_factor a) s @ ap (concat _) (ap_idmap _).
    Definition section_extension_layer_total2 (a : sections U) (s : layer U a) :=
      (with_layer reindex_sigma a) s.
  End Layer2.

  Section Layer3.
    Local Notation sections U := (cochain3 proper inclusive weaken rank U X).
    Local Notation cut V U j a := (@res3 Cell proper inclusive weaken rank V U j X a).
    Local Notation constant U := (@const3 Cell proper inclusive weaken rank U X).
    Local Definition boundary3 (U : Cells) (a : sections U) p (u : cert U p) :=
      {x : X & cut (below p) U (face u) a = constant (below p) x}.
    Definition section_extension_layer3 (U : Cells) (a : sections U) :=
      layer_fields 3%nat U (boundary3 U a).

    Context {V U : Cells} {alpha beta : forall p, V p -> U p} (e : alpha = beta).
    Local Notation layer := section_extension_layer3.
    Local Notation "'with_layer' f a" :=
      (f (fun p => rank p = 3%nat) (cert U) (cert V) (boundary3 U a)
        (fun j p => change_index V U j p) (fun j => cut V U j a)
        (layer V) (fun j s => s) alpha beta e) (at level 10, f at level 0, a at level 0).
    Definition section_extension_layer_path3 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section a) s.
    Definition section_extension_layer_transport3 (a : sections U) (s : layer V (cut V U alpha a)) :=
      (with_layer reindex_pointwise a) s.
    Definition section_extension_layer_factor3 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section_factor a) s @ ap (concat _) (ap_idmap _).
    Definition section_extension_layer_total3 (a : sections U) (s : layer U a) :=
      (with_layer reindex_sigma a) s.
  End Layer3.

  Section Layer4.
    Local Notation sections U := (cochain4 proper inclusive weaken rank U X).
    Local Notation cut V U j a := (@res4 Cell proper inclusive weaken rank V U j X a).
    Local Notation constant U := (@const4 Cell proper inclusive weaken rank U X).
    Local Definition boundary4 (U : Cells) (a : sections U) p (u : cert U p) :=
      {x : X & cut (below p) U (face u) a = constant (below p) x}.
    Definition section_extension_layer4 (U : Cells) (a : sections U) :=
      layer_fields 4%nat U (boundary4 U a).

    Context {V U : Cells} {alpha beta : forall p, V p -> U p} (e : alpha = beta).
    Local Notation layer := section_extension_layer4.
    Local Notation "'with_layer' f a" :=
      (f (fun p => rank p = 4%nat) (cert U) (cert V) (boundary4 U a)
        (fun j p => change_index V U j p) (fun j => cut V U j a)
        (layer V) (fun j s => s) alpha beta e) (at level 10, f at level 0, a at level 0).
    Definition section_extension_layer_path4 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section a) s.
    Definition section_extension_layer_transport4 (a : sections U) (s : layer V (cut V U alpha a)) :=
      (with_layer reindex_pointwise a) s.
    Definition section_extension_layer_factor4 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section_factor a) s @ ap (concat _) (ap_idmap _).
    Definition section_extension_layer_total4 (a : sections U) (s : layer U a) :=
      (with_layer reindex_sigma a) s.
  End Layer4.

  Section Layer5.
    Local Notation sections U := (cochain5 proper inclusive weaken rank U X).
    Local Notation cut V U j a := (@res5 Cell proper inclusive weaken rank V U j X a).
    Local Notation constant U := (@const5 Cell proper inclusive weaken rank U X).
    Local Definition boundary5 (U : Cells) (a : sections U) p (u : cert U p) :=
      {x : X & cut (below p) U (face u) a = constant (below p) x}.
    Definition section_extension_layer5 (U : Cells) (a : sections U) :=
      layer_fields 5%nat U (boundary5 U a).

    Context {V U : Cells} {alpha beta : forall p, V p -> U p} (e : alpha = beta).
    Local Notation layer := section_extension_layer5.
    Local Notation "'with_layer' f a" :=
      (f (fun p => rank p = 5%nat) (cert U) (cert V) (boundary5 U a)
        (fun j p => change_index V U j p) (fun j => cut V U j a)
        (layer V) (fun j s => s) alpha beta e) (at level 10, f at level 0, a at level 0).
    Definition section_extension_layer_path5 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section a) s.
    Definition section_extension_layer_transport5 (a : sections U) (s : layer V (cut V U alpha a)) :=
      (with_layer reindex_pointwise a) s.
    Definition section_extension_layer_factor5 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section_factor a) s @ ap (concat _) (ap_idmap _).
    Definition section_extension_layer_total5 (a : sections U) (s : layer U a) :=
      (with_layer reindex_sigma a) s.
  End Layer5.

  Section Layer6.
    Local Notation sections U := (cochain6 proper inclusive weaken rank U X).
    Local Notation cut V U j a := (@res6 Cell proper inclusive weaken rank V U j X a).
    Local Notation constant U := (@const6 Cell proper inclusive weaken rank U X).
    Local Definition boundary6 (U : Cells) (a : sections U) p (u : cert U p) :=
      {x : X & cut (below p) U (face u) a = constant (below p) x}.
    Definition section_extension_layer6 (U : Cells) (a : sections U) :=
      layer_fields 6%nat U (boundary6 U a).

    Context {V U : Cells} {alpha beta : forall p, V p -> U p} (e : alpha = beta).
    Local Notation layer := section_extension_layer6.
    Local Notation "'with_layer' f a" :=
      (f (fun p => rank p = 6%nat) (cert U) (cert V) (boundary6 U a)
        (fun j p => change_index V U j p) (fun j => cut V U j a)
        (layer V) (fun j s => s) alpha beta e) (at level 10, f at level 0, a at level 0).
    Definition section_extension_layer_path6 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section a) s.
    Definition section_extension_layer_transport6 (a : sections U) (s : layer V (cut V U alpha a)) :=
      (with_layer reindex_pointwise a) s.
    Definition section_extension_layer_factor6 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section_factor a) s @ ap (concat _) (ap_idmap _).
    Definition section_extension_layer_total6 (a : sections U) (s : layer U a) :=
      (with_layer reindex_sigma a) s.
  End Layer6.

  Section Layer7.
    Local Notation sections U := (cochain7 proper inclusive weaken rank U X).
    Local Notation cut V U j a := (@res7 Cell proper inclusive weaken rank V U j X a).
    Local Notation constant U := (@const7 Cell proper inclusive weaken rank U X).
    Local Definition boundary7 (U : Cells) (a : sections U) p (u : cert U p) :=
      {x : X & cut (below p) U (face u) a = constant (below p) x}.
    Definition section_extension_layer7 (U : Cells) (a : sections U) :=
      layer_fields 7%nat U (boundary7 U a).

    Context {V U : Cells} {alpha beta : forall p, V p -> U p} (e : alpha = beta).
    Local Notation layer := section_extension_layer7.
    Local Notation "'with_layer' f a" :=
      (f (fun p => rank p = 7%nat) (cert U) (cert V) (boundary7 U a)
        (fun j p => change_index V U j p) (fun j => cut V U j a)
        (layer V) (fun j s => s) alpha beta e) (at level 10, f at level 0, a at level 0).
    Definition section_extension_layer_path7 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section a) s.
    Definition section_extension_layer_transport7 (a : sections U) (s : layer V (cut V U alpha a)) :=
      (with_layer reindex_pointwise a) s.
    Definition section_extension_layer_factor7 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section_factor a) s @ ap (concat _) (ap_idmap _).
    Definition section_extension_layer_total7 (a : sections U) (s : layer U a) :=
      (with_layer reindex_sigma a) s.
  End Layer7.

  Section Layer8.
    Local Notation sections U := (cochain8 proper inclusive weaken rank U X).
    Local Notation cut V U j a := (@res8 Cell proper inclusive weaken rank V U j X a).
    Local Notation constant U := (@const8 Cell proper inclusive weaken rank U X).
    Local Definition boundary8 (U : Cells) (a : sections U) p (u : cert U p) :=
      {x : X & cut (below p) U (face u) a = constant (below p) x}.
    Definition section_extension_layer8 (U : Cells) (a : sections U) :=
      layer_fields 8%nat U (boundary8 U a).

    Context {V U : Cells} {alpha beta : forall p, V p -> U p} (e : alpha = beta).
    Local Notation layer := section_extension_layer8.
    Local Notation "'with_layer' f a" :=
      (f (fun p => rank p = 8%nat) (cert U) (cert V) (boundary8 U a)
        (fun j p => change_index V U j p) (fun j => cut V U j a)
        (layer V) (fun j s => s) alpha beta e) (at level 10, f at level 0, a at level 0).
    Definition section_extension_layer_path8 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section a) s.
    Definition section_extension_layer_transport8 (a : sections U) (s : layer V (cut V U alpha a)) :=
      (with_layer reindex_pointwise a) s.
    Definition section_extension_layer_factor8 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section_factor a) s @ ap (concat _) (ap_idmap _).
    Definition section_extension_layer_total8 (a : sections U) (s : layer U a) :=
      (with_layer reindex_sigma a) s.
  End Layer8.

  Section Layer9.
    Local Notation sections U := (cochain9 proper inclusive weaken rank U X).
    Local Notation cut V U j a := (@res9 Cell proper inclusive weaken rank V U j X a).
    Local Notation constant U := (@const9 Cell proper inclusive weaken rank U X).
    Local Definition boundary9 (U : Cells) (a : sections U) p (u : cert U p) :=
      {x : X & cut (below p) U (face u) a = constant (below p) x}.
    Definition section_extension_layer9 (U : Cells) (a : sections U) :=
      layer_fields 9%nat U (boundary9 U a).

    Context {V U : Cells} {alpha beta : forall p, V p -> U p} (e : alpha = beta).
    Local Notation layer := section_extension_layer9.
    Local Notation "'with_layer' f a" :=
      (f (fun p => rank p = 9%nat) (cert U) (cert V) (boundary9 U a)
        (fun j p => change_index V U j p) (fun j => cut V U j a)
        (layer V) (fun j s => s) alpha beta e) (at level 10, f at level 0, a at level 0).
    Definition section_extension_layer_path9 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section a) s.
    Definition section_extension_layer_transport9 (a : sections U) (s : layer V (cut V U alpha a)) :=
      (with_layer reindex_pointwise a) s.
    Definition section_extension_layer_factor9 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section_factor a) s @ ap (concat _) (ap_idmap _).
    Definition section_extension_layer_total9 (a : sections U) (s : layer U a) :=
      (with_layer reindex_sigma a) s.
  End Layer9.

  Section Layer10.
    Local Notation sections U := (cochain10 proper inclusive weaken rank U X).
    Local Notation cut V U j a := (@res10 Cell proper inclusive weaken rank V U j X a).
    Local Notation constant U := (@const10 Cell proper inclusive weaken rank U X).
    Local Definition boundary10 (U : Cells) (a : sections U) p (u : cert U p) :=
      {x : X & cut (below p) U (face u) a = constant (below p) x}.
    Definition section_extension_layer10 (U : Cells) (a : sections U) :=
      layer_fields 10%nat U (boundary10 U a).

    Context {V U : Cells} {alpha beta : forall p, V p -> U p} (e : alpha = beta).
    Local Notation layer := section_extension_layer10.
    Local Notation "'with_layer' f a" :=
      (f (fun p => rank p = 10%nat) (cert U) (cert V) (boundary10 U a)
        (fun j p => change_index V U j p) (fun j => cut V U j a)
        (layer V) (fun j s => s) alpha beta e) (at level 10, f at level 0, a at level 0).
    Definition section_extension_layer_path10 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section a) s.
    Definition section_extension_layer_transport10 (a : sections U) (s : layer V (cut V U alpha a)) :=
      (with_layer reindex_pointwise a) s.
    Definition section_extension_layer_factor10 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section_factor a) s @ ap (concat _) (ap_idmap _).
    Definition section_extension_layer_total10 (a : sections U) (s : layer U a) :=
      (with_layer reindex_sigma a) s.
  End Layer10.

  Section Layer11.
    Local Notation sections U := (cochain11 proper inclusive weaken rank U X).
    Local Notation cut V U j a := (@res11 Cell proper inclusive weaken rank V U j X a).
    Local Notation constant U := (@const11 Cell proper inclusive weaken rank U X).
    Local Definition boundary11 (U : Cells) (a : sections U) p (u : cert U p) :=
      {x : X & cut (below p) U (face u) a = constant (below p) x}.
    Definition section_extension_layer11 (U : Cells) (a : sections U) :=
      layer_fields 11%nat U (boundary11 U a).

    Context {V U : Cells} {alpha beta : forall p, V p -> U p} (e : alpha = beta).
    Local Notation layer := section_extension_layer11.
    Local Notation "'with_layer' f a" :=
      (f (fun p => rank p = 11%nat) (cert U) (cert V) (boundary11 U a)
        (fun j p => change_index V U j p) (fun j => cut V U j a)
        (layer V) (fun j s => s) alpha beta e) (at level 10, f at level 0, a at level 0).
    Definition section_extension_layer_path11 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section a) s.
    Definition section_extension_layer_transport11 (a : sections U) (s : layer V (cut V U alpha a)) :=
      (with_layer reindex_pointwise a) s.
    Definition section_extension_layer_factor11 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section_factor a) s @ ap (concat _) (ap_idmap _).
    Definition section_extension_layer_total11 (a : sections U) (s : layer U a) :=
      (with_layer reindex_sigma a) s.
  End Layer11.

  Section Layer12.
    Local Notation sections U := (cochain12 proper inclusive weaken rank U X).
    Local Notation cut V U j a := (@res12 Cell proper inclusive weaken rank V U j X a).
    Local Notation constant U := (@const12 Cell proper inclusive weaken rank U X).
    Local Definition boundary12 (U : Cells) (a : sections U) p (u : cert U p) :=
      {x : X & cut (below p) U (face u) a = constant (below p) x}.
    Definition section_extension_layer12 (U : Cells) (a : sections U) :=
      layer_fields 12%nat U (boundary12 U a).

    Context {V U : Cells} {alpha beta : forall p, V p -> U p} (e : alpha = beta).
    Local Notation layer := section_extension_layer12.
    Local Notation "'with_layer' f a" :=
      (f (fun p => rank p = 12%nat) (cert U) (cert V) (boundary12 U a)
        (fun j p => change_index V U j p) (fun j => cut V U j a)
        (layer V) (fun j s => s) alpha beta e) (at level 10, f at level 0, a at level 0).
    Definition section_extension_layer_path12 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section a) s.
    Definition section_extension_layer_transport12 (a : sections U) (s : layer V (cut V U alpha a)) :=
      (with_layer reindex_pointwise a) s.
    Definition section_extension_layer_factor12 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section_factor a) s @ ap (concat _) (ap_idmap _).
    Definition section_extension_layer_total12 (a : sections U) (s : layer U a) :=
      (with_layer reindex_sigma a) s.
  End Layer12.

  Section Layer13.
    Local Notation sections U := (cochain13 proper inclusive weaken rank U X).
    Local Notation cut V U j a := (@res13 Cell proper inclusive weaken rank V U j X a).
    Local Notation constant U := (@const13 Cell proper inclusive weaken rank U X).
    Local Definition boundary13 (U : Cells) (a : sections U) p (u : cert U p) :=
      {x : X & cut (below p) U (face u) a = constant (below p) x}.
    Definition section_extension_layer13 (U : Cells) (a : sections U) :=
      layer_fields 13%nat U (boundary13 U a).

    Context {V U : Cells} {alpha beta : forall p, V p -> U p} (e : alpha = beta).
    Local Notation layer := section_extension_layer13.
    Local Notation "'with_layer' f a" :=
      (f (fun p => rank p = 13%nat) (cert U) (cert V) (boundary13 U a)
        (fun j p => change_index V U j p) (fun j => cut V U j a)
        (layer V) (fun j s => s) alpha beta e) (at level 10, f at level 0, a at level 0).
    Definition section_extension_layer_path13 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section a) s.
    Definition section_extension_layer_transport13 (a : sections U) (s : layer V (cut V U alpha a)) :=
      (with_layer reindex_pointwise a) s.
    Definition section_extension_layer_factor13 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section_factor a) s @ ap (concat _) (ap_idmap _).
    Definition section_extension_layer_total13 (a : sections U) (s : layer U a) :=
      (with_layer reindex_sigma a) s.
  End Layer13.

  Section Layer14.
    Local Notation sections U := (cochain14 proper inclusive weaken rank U X).
    Local Notation cut V U j a := (@res14 Cell proper inclusive weaken rank V U j X a).
    Local Notation constant U := (@const14 Cell proper inclusive weaken rank U X).
    Local Definition boundary14 (U : Cells) (a : sections U) p (u : cert U p) :=
      {x : X & cut (below p) U (face u) a = constant (below p) x}.
    Definition section_extension_layer14 (U : Cells) (a : sections U) :=
      layer_fields 14%nat U (boundary14 U a).

    Context {V U : Cells} {alpha beta : forall p, V p -> U p} (e : alpha = beta).
    Local Notation layer := section_extension_layer14.
    Local Notation "'with_layer' f a" :=
      (f (fun p => rank p = 14%nat) (cert U) (cert V) (boundary14 U a)
        (fun j p => change_index V U j p) (fun j => cut V U j a)
        (layer V) (fun j s => s) alpha beta e) (at level 10, f at level 0, a at level 0).
    Definition section_extension_layer_path14 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section a) s.
    Definition section_extension_layer_transport14 (a : sections U) (s : layer V (cut V U alpha a)) :=
      (with_layer reindex_pointwise a) s.
    Definition section_extension_layer_factor14 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section_factor a) s @ ap (concat _) (ap_idmap _).
    Definition section_extension_layer_total14 (a : sections U) (s : layer U a) :=
      (with_layer reindex_sigma a) s.
  End Layer14.

  Section Layer15.
    Local Notation sections U := (cochain15 proper inclusive weaken rank U X).
    Local Notation cut V U j a := (@res15 Cell proper inclusive weaken rank V U j X a).
    Local Notation constant U := (@const15 Cell proper inclusive weaken rank U X).
    Local Definition boundary15 (U : Cells) (a : sections U) p (u : cert U p) :=
      {x : X & cut (below p) U (face u) a = constant (below p) x}.
    Definition section_extension_layer15 (U : Cells) (a : sections U) :=
      layer_fields 15%nat U (boundary15 U a).

    Context {V U : Cells} {alpha beta : forall p, V p -> U p} (e : alpha = beta).
    Local Notation layer := section_extension_layer15.
    Local Notation "'with_layer' f a" :=
      (f (fun p => rank p = 15%nat) (cert U) (cert V) (boundary15 U a)
        (fun j p => change_index V U j p) (fun j => cut V U j a)
        (layer V) (fun j s => s) alpha beta e) (at level 10, f at level 0, a at level 0).
    Definition section_extension_layer_path15 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section a) s.
    Definition section_extension_layer_transport15 (a : sections U) (s : layer V (cut V U alpha a)) :=
      (with_layer reindex_pointwise a) s.
    Definition section_extension_layer_factor15 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section_factor a) s @ ap (concat _) (ap_idmap _).
    Definition section_extension_layer_total15 (a : sections U) (s : layer U a) :=
      (with_layer reindex_sigma a) s.
  End Layer15.

  Section Layer16.
    Local Notation sections U := (cochain16 proper inclusive weaken rank U X).
    Local Notation cut V U j a := (@res16 Cell proper inclusive weaken rank V U j X a).
    Local Notation constant U := (@const16 Cell proper inclusive weaken rank U X).
    Local Definition boundary16 (U : Cells) (a : sections U) p (u : cert U p) :=
      {x : X & cut (below p) U (face u) a = constant (below p) x}.
    Definition section_extension_layer16 (U : Cells) (a : sections U) :=
      layer_fields 16%nat U (boundary16 U a).

    Context {V U : Cells} {alpha beta : forall p, V p -> U p} (e : alpha = beta).
    Local Notation layer := section_extension_layer16.
    Local Notation "'with_layer' f a" :=
      (f (fun p => rank p = 16%nat) (cert U) (cert V) (boundary16 U a)
        (fun j p => change_index V U j p) (fun j => cut V U j a)
        (layer V) (fun j s => s) alpha beta e) (at level 10, f at level 0, a at level 0).
    Definition section_extension_layer_path16 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section a) s.
    Definition section_extension_layer_transport16 (a : sections U) (s : layer V (cut V U alpha a)) :=
      (with_layer reindex_pointwise a) s.
    Definition section_extension_layer_factor16 (a : sections U) (s : layer U a) :=
      (with_layer reindex_section_factor a) s @ ap (concat _) (ap_idmap _).
    Definition section_extension_layer_total16 (a : sections U) (s : layer U a) :=
      (with_layer reindex_sigma a) s.
  End Layer16.
End Layers.

Section Descent.
  Context `{Funext} {Cell : Type0} (proper inclusive : Cell -> Cell -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : Cell -> nat)
    (U L R I : Cell -> Type0)
    {propU : forall p, IsHProp (U p)} {propL : forall p, IsHProp (L p)}
    {propR : forall p, IsHProp (R p)} {propI : forall p, IsHProp (I p)}.
  Local Existing Instances propU propL propR propI.
  Context (lu : forall p, L p -> U p) (ru : forall p, R p -> U p)
    (il : forall p, I p -> L p) (ir : forall p, I p -> R p).
  Local Notation CU := (certificate inclusive U).
  Local Notation CL := (certificate inclusive L).
  Local Notation CR := (certificate inclusive R).
  Local Notation CI := (certificate inclusive I).
  Context (both : forall p, CL p -> CR p -> CI p)
    (neither : forall p, (CL p -> Empty) -> (CR p -> Empty) -> CU p -> Empty)
    (dl : forall p, Decidable (CL p)) (dr : forall p, Decidable (CR p)) (X : Type0).

  Local Definition inclusion_square : (fun p i => lu p (il p i)) =
    (fun p i => ru p (ir p i))
    := path_forall _ _ (fun p => path_forall _ _ (fun i => path_ishprop _ _)).
  Local Definition cell_square p (i : CI p)
    := ap (fun j => map_certificate inclusive j i) inclusion_square.

  Definition excision_square0 (a : cochain0 U X)
    : @res0 Cell I L il X (@res0 Cell L U lu X a) =
      @res0 Cell I R ir X (@res0 Cell R U ru X a)
    := ap (fun j => @res0 Cell I U j X a) inclusion_square.

  Definition excision_square1 (a : cochain1 proper inclusive weaken rank U X)
    : @res1 Cell proper inclusive weaken rank I L il X (@res1 Cell proper inclusive weaken rank L U lu X a) =
      @res1 Cell proper inclusive weaken rank I R ir X (@res1 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res1 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square2 (a : cochain2 proper inclusive weaken rank U X)
    : @res2 Cell proper inclusive weaken rank I L il X (@res2 Cell proper inclusive weaken rank L U lu X a) =
      @res2 Cell proper inclusive weaken rank I R ir X (@res2 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res2 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square3 (a : cochain3 proper inclusive weaken rank U X)
    : @res3 Cell proper inclusive weaken rank I L il X (@res3 Cell proper inclusive weaken rank L U lu X a) =
      @res3 Cell proper inclusive weaken rank I R ir X (@res3 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res3 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square4 (a : cochain4 proper inclusive weaken rank U X)
    : @res4 Cell proper inclusive weaken rank I L il X (@res4 Cell proper inclusive weaken rank L U lu X a) =
      @res4 Cell proper inclusive weaken rank I R ir X (@res4 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res4 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square5 (a : cochain5 proper inclusive weaken rank U X)
    : @res5 Cell proper inclusive weaken rank I L il X (@res5 Cell proper inclusive weaken rank L U lu X a) =
      @res5 Cell proper inclusive weaken rank I R ir X (@res5 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res5 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square6 (a : cochain6 proper inclusive weaken rank U X)
    : @res6 Cell proper inclusive weaken rank I L il X (@res6 Cell proper inclusive weaken rank L U lu X a) =
      @res6 Cell proper inclusive weaken rank I R ir X (@res6 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res6 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square7 (a : cochain7 proper inclusive weaken rank U X)
    : @res7 Cell proper inclusive weaken rank I L il X (@res7 Cell proper inclusive weaken rank L U lu X a) =
      @res7 Cell proper inclusive weaken rank I R ir X (@res7 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res7 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square8 (a : cochain8 proper inclusive weaken rank U X)
    : @res8 Cell proper inclusive weaken rank I L il X (@res8 Cell proper inclusive weaken rank L U lu X a) =
      @res8 Cell proper inclusive weaken rank I R ir X (@res8 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res8 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square9 (a : cochain9 proper inclusive weaken rank U X)
    : @res9 Cell proper inclusive weaken rank I L il X (@res9 Cell proper inclusive weaken rank L U lu X a) =
      @res9 Cell proper inclusive weaken rank I R ir X (@res9 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res9 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square10 (a : cochain10 proper inclusive weaken rank U X)
    : @res10 Cell proper inclusive weaken rank I L il X (@res10 Cell proper inclusive weaken rank L U lu X a) =
      @res10 Cell proper inclusive weaken rank I R ir X (@res10 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res10 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square11 (a : cochain11 proper inclusive weaken rank U X)
    : @res11 Cell proper inclusive weaken rank I L il X (@res11 Cell proper inclusive weaken rank L U lu X a) =
      @res11 Cell proper inclusive weaken rank I R ir X (@res11 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res11 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square12 (a : cochain12 proper inclusive weaken rank U X)
    : @res12 Cell proper inclusive weaken rank I L il X (@res12 Cell proper inclusive weaken rank L U lu X a) =
      @res12 Cell proper inclusive weaken rank I R ir X (@res12 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res12 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square13 (a : cochain13 proper inclusive weaken rank U X)
    : @res13 Cell proper inclusive weaken rank I L il X (@res13 Cell proper inclusive weaken rank L U lu X a) =
      @res13 Cell proper inclusive weaken rank I R ir X (@res13 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res13 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square14 (a : cochain14 proper inclusive weaken rank U X)
    : @res14 Cell proper inclusive weaken rank I L il X (@res14 Cell proper inclusive weaken rank L U lu X a) =
      @res14 Cell proper inclusive weaken rank I R ir X (@res14 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res14 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square15 (a : cochain15 proper inclusive weaken rank U X)
    : @res15 Cell proper inclusive weaken rank I L il X (@res15 Cell proper inclusive weaken rank L U lu X a) =
      @res15 Cell proper inclusive weaken rank I R ir X (@res15 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res15 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square16 (a : cochain16 proper inclusive weaken rank U X)
    : @res16 Cell proper inclusive weaken rank I L il X (@res16 Cell proper inclusive weaken rank L U lu X a) =
      @res16 Cell proper inclusive weaken rank I R ir X (@res16 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res16 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square17 (a : cochain17 proper inclusive weaken rank U X)
    : @res17 Cell proper inclusive weaken rank I L il X (@res17 Cell proper inclusive weaken rank L U lu X a) =
      @res17 Cell proper inclusive weaken rank I R ir X (@res17 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res17 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  (** Extending a pullback by a grade adds the pullback of its matching fields.
      The same dependent-field comparison proves every successor step. *)
  Local Ltac extend_excision height prev_res next_res prev_square next_square
      fiber_square layer edge field_transport factor edge_total prev_excision :=
    unfold IsPullback;
    refine (@isequiv_homotopic _ _ (pullback_corec fiber_square)
      (pullback_corec next_square) _
      (fun z => ap (fun q =>
        (next_res L U lu X z; next_res R U ru X z; q))
        (edge_total z.1 z.2)));
    refine (section_total_pullback
        (prev_res L U lu X) (prev_res R U ru X)
        (prev_res I L il X) (prev_res I R ir X) prev_square
        (layer U) (layer L) (layer R) (layer I)
        (fun _ s p r l => s p r (map_certificate inclusive lu l))
        (fun _ s p r t => s p r (map_certificate inclusive ru t))
        (fun _ s p r i => s p r (map_certificate inclusive il i))
        (fun _ s p r i => s p r (map_certificate inclusive ir i))
        edge prev_excision _);
    let a := fresh "section" in intro a;
    refine (pullback_change_left
        (fun s => field_transport a
          (fun p r i => s p r (map_certificate inclusive il i)))
        (edge a) _
        (factor a) _);
      exact (fields_pullback (fun p => rank p = height) CU CL CR CI
        (fun p => @map_certificate Cell inclusive L U lu p)
        (fun p => @map_certificate Cell inclusive R U ru p)
        (fun p => @map_certificate Cell inclusive I L il p)
        (fun p => @map_certificate Cell inclusive I R ir p)
        both neither cell_square dl dr _).

  Definition excision0 : IsPullback excision_square0.
  Proof. unfold IsPullback, Pullback. apply isequiv_contr_contr. Defined.

  Local Definition lifted_square0 (z : cochain1 proper inclusive weaken rank U X)
    : @res1 Cell proper inclusive weaken rank I L il X (@res1 Cell proper inclusive weaken rank L U lu X z) =
      @res1 Cell proper inclusive weaken rank I R ir X (@res1 Cell proper inclusive weaken rank R U ru X z)
    := path_sigma' ((section_extension_layer0 proper inclusive weaken rank X) I) (excision_square0 z.1)
       (section_extension_layer_path0 proper inclusive weaken rank X inclusion_square z.1 z.2).

  Definition excision1 : IsPullback excision_square1.
  Proof.
    extend_excision 0%nat (@res0 Cell) (@res1 Cell proper inclusive weaken rank)
      excision_square0 excision_square1 lifted_square0
      (section_extension_layer0 proper inclusive weaken rank X)
      (section_extension_layer_path0 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_transport0 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_factor0 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_total0 proper inclusive weaken rank X inclusion_square)
      excision0.
  Qed.

  Local Definition lifted_square1 (z : cochain2 proper inclusive weaken rank U X)
    : @res2 Cell proper inclusive weaken rank I L il X (@res2 Cell proper inclusive weaken rank L U lu X z) =
      @res2 Cell proper inclusive weaken rank I R ir X (@res2 Cell proper inclusive weaken rank R U ru X z)
    := path_sigma' ((section_extension_layer1 proper inclusive weaken rank X) I) (excision_square1 z.1)
       (section_extension_layer_path1 proper inclusive weaken rank X inclusion_square z.1 z.2).

  Definition excision2 : IsPullback excision_square2.
  Proof.
    extend_excision 1%nat (@res1 Cell proper inclusive weaken rank) (@res2 Cell proper inclusive weaken rank)
      excision_square1 excision_square2 lifted_square1
      (section_extension_layer1 proper inclusive weaken rank X)
      (section_extension_layer_path1 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_transport1 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_factor1 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_total1 proper inclusive weaken rank X inclusion_square)
      excision1.
  Qed.

  Local Definition lifted_square2 (z : cochain3 proper inclusive weaken rank U X)
    : @res3 Cell proper inclusive weaken rank I L il X (@res3 Cell proper inclusive weaken rank L U lu X z) =
      @res3 Cell proper inclusive weaken rank I R ir X (@res3 Cell proper inclusive weaken rank R U ru X z)
    := path_sigma' ((section_extension_layer2 proper inclusive weaken rank X) I) (excision_square2 z.1)
       (section_extension_layer_path2 proper inclusive weaken rank X inclusion_square z.1 z.2).

  Definition excision3 : IsPullback excision_square3.
  Proof.
    extend_excision 2%nat (@res2 Cell proper inclusive weaken rank) (@res3 Cell proper inclusive weaken rank)
      excision_square2 excision_square3 lifted_square2
      (section_extension_layer2 proper inclusive weaken rank X)
      (section_extension_layer_path2 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_transport2 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_factor2 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_total2 proper inclusive weaken rank X inclusion_square)
      excision2.
  Qed.

  Local Definition lifted_square3 (z : cochain4 proper inclusive weaken rank U X)
    : @res4 Cell proper inclusive weaken rank I L il X (@res4 Cell proper inclusive weaken rank L U lu X z) =
      @res4 Cell proper inclusive weaken rank I R ir X (@res4 Cell proper inclusive weaken rank R U ru X z)
    := path_sigma' ((section_extension_layer3 proper inclusive weaken rank X) I) (excision_square3 z.1)
       (section_extension_layer_path3 proper inclusive weaken rank X inclusion_square z.1 z.2).

  Definition excision4 : IsPullback excision_square4.
  Proof.
    extend_excision 3%nat (@res3 Cell proper inclusive weaken rank) (@res4 Cell proper inclusive weaken rank)
      excision_square3 excision_square4 lifted_square3
      (section_extension_layer3 proper inclusive weaken rank X)
      (section_extension_layer_path3 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_transport3 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_factor3 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_total3 proper inclusive weaken rank X inclusion_square)
      excision3.
  Qed.

  Local Definition lifted_square4 (z : cochain5 proper inclusive weaken rank U X)
    : @res5 Cell proper inclusive weaken rank I L il X (@res5 Cell proper inclusive weaken rank L U lu X z) =
      @res5 Cell proper inclusive weaken rank I R ir X (@res5 Cell proper inclusive weaken rank R U ru X z)
    := path_sigma' ((section_extension_layer4 proper inclusive weaken rank X) I) (excision_square4 z.1)
       (section_extension_layer_path4 proper inclusive weaken rank X inclusion_square z.1 z.2).

  Definition excision5 : IsPullback excision_square5.
  Proof.
    extend_excision 4%nat (@res4 Cell proper inclusive weaken rank) (@res5 Cell proper inclusive weaken rank)
      excision_square4 excision_square5 lifted_square4
      (section_extension_layer4 proper inclusive weaken rank X)
      (section_extension_layer_path4 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_transport4 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_factor4 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_total4 proper inclusive weaken rank X inclusion_square)
      excision4.
  Qed.

  Local Definition lifted_square5 (z : cochain6 proper inclusive weaken rank U X)
    : @res6 Cell proper inclusive weaken rank I L il X (@res6 Cell proper inclusive weaken rank L U lu X z) =
      @res6 Cell proper inclusive weaken rank I R ir X (@res6 Cell proper inclusive weaken rank R U ru X z)
    := path_sigma' ((section_extension_layer5 proper inclusive weaken rank X) I) (excision_square5 z.1)
       (section_extension_layer_path5 proper inclusive weaken rank X inclusion_square z.1 z.2).

  Definition excision6 : IsPullback excision_square6.
  Proof.
    extend_excision 5%nat (@res5 Cell proper inclusive weaken rank) (@res6 Cell proper inclusive weaken rank)
      excision_square5 excision_square6 lifted_square5
      (section_extension_layer5 proper inclusive weaken rank X)
      (section_extension_layer_path5 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_transport5 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_factor5 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_total5 proper inclusive weaken rank X inclusion_square)
      excision5.
  Qed.

  Local Definition lifted_square6 (z : cochain7 proper inclusive weaken rank U X)
    : @res7 Cell proper inclusive weaken rank I L il X (@res7 Cell proper inclusive weaken rank L U lu X z) =
      @res7 Cell proper inclusive weaken rank I R ir X (@res7 Cell proper inclusive weaken rank R U ru X z)
    := path_sigma' ((section_extension_layer6 proper inclusive weaken rank X) I) (excision_square6 z.1)
       (section_extension_layer_path6 proper inclusive weaken rank X inclusion_square z.1 z.2).

  Definition excision7 : IsPullback excision_square7.
  Proof.
    extend_excision 6%nat (@res6 Cell proper inclusive weaken rank) (@res7 Cell proper inclusive weaken rank)
      excision_square6 excision_square7 lifted_square6
      (section_extension_layer6 proper inclusive weaken rank X)
      (section_extension_layer_path6 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_transport6 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_factor6 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_total6 proper inclusive weaken rank X inclusion_square)
      excision6.
  Qed.

  Local Definition lifted_square7 (z : cochain8 proper inclusive weaken rank U X)
    : @res8 Cell proper inclusive weaken rank I L il X (@res8 Cell proper inclusive weaken rank L U lu X z) =
      @res8 Cell proper inclusive weaken rank I R ir X (@res8 Cell proper inclusive weaken rank R U ru X z)
    := path_sigma' ((section_extension_layer7 proper inclusive weaken rank X) I) (excision_square7 z.1)
       (section_extension_layer_path7 proper inclusive weaken rank X inclusion_square z.1 z.2).

  Definition excision8 : IsPullback excision_square8.
  Proof.
    extend_excision 7%nat (@res7 Cell proper inclusive weaken rank) (@res8 Cell proper inclusive weaken rank)
      excision_square7 excision_square8 lifted_square7
      (section_extension_layer7 proper inclusive weaken rank X)
      (section_extension_layer_path7 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_transport7 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_factor7 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_total7 proper inclusive weaken rank X inclusion_square)
      excision7.
  Qed.

  Local Definition lifted_square8 (z : cochain9 proper inclusive weaken rank U X)
    : @res9 Cell proper inclusive weaken rank I L il X (@res9 Cell proper inclusive weaken rank L U lu X z) =
      @res9 Cell proper inclusive weaken rank I R ir X (@res9 Cell proper inclusive weaken rank R U ru X z)
    := path_sigma' ((section_extension_layer8 proper inclusive weaken rank X) I) (excision_square8 z.1)
       (section_extension_layer_path8 proper inclusive weaken rank X inclusion_square z.1 z.2).

  Definition excision9 : IsPullback excision_square9.
  Proof.
    extend_excision 8%nat (@res8 Cell proper inclusive weaken rank) (@res9 Cell proper inclusive weaken rank)
      excision_square8 excision_square9 lifted_square8
      (section_extension_layer8 proper inclusive weaken rank X)
      (section_extension_layer_path8 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_transport8 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_factor8 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_total8 proper inclusive weaken rank X inclusion_square)
      excision8.
  Qed.

  Local Definition lifted_square9 (z : cochain10 proper inclusive weaken rank U X)
    : @res10 Cell proper inclusive weaken rank I L il X (@res10 Cell proper inclusive weaken rank L U lu X z) =
      @res10 Cell proper inclusive weaken rank I R ir X (@res10 Cell proper inclusive weaken rank R U ru X z)
    := path_sigma' ((section_extension_layer9 proper inclusive weaken rank X) I) (excision_square9 z.1)
       (section_extension_layer_path9 proper inclusive weaken rank X inclusion_square z.1 z.2).

  Definition excision10 : IsPullback excision_square10.
  Proof.
    extend_excision 9%nat (@res9 Cell proper inclusive weaken rank) (@res10 Cell proper inclusive weaken rank)
      excision_square9 excision_square10 lifted_square9
      (section_extension_layer9 proper inclusive weaken rank X)
      (section_extension_layer_path9 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_transport9 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_factor9 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_total9 proper inclusive weaken rank X inclusion_square)
      excision9.
  Qed.

  Local Definition lifted_square10 (z : cochain11 proper inclusive weaken rank U X)
    : @res11 Cell proper inclusive weaken rank I L il X (@res11 Cell proper inclusive weaken rank L U lu X z) =
      @res11 Cell proper inclusive weaken rank I R ir X (@res11 Cell proper inclusive weaken rank R U ru X z)
    := path_sigma' ((section_extension_layer10 proper inclusive weaken rank X) I) (excision_square10 z.1)
       (section_extension_layer_path10 proper inclusive weaken rank X inclusion_square z.1 z.2).

  Definition excision11 : IsPullback excision_square11.
  Proof.
    extend_excision 10%nat (@res10 Cell proper inclusive weaken rank) (@res11 Cell proper inclusive weaken rank)
      excision_square10 excision_square11 lifted_square10
      (section_extension_layer10 proper inclusive weaken rank X)
      (section_extension_layer_path10 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_transport10 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_factor10 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_total10 proper inclusive weaken rank X inclusion_square)
      excision10.
  Qed.

  Local Definition lifted_square11 (z : cochain12 proper inclusive weaken rank U X)
    : @res12 Cell proper inclusive weaken rank I L il X (@res12 Cell proper inclusive weaken rank L U lu X z) =
      @res12 Cell proper inclusive weaken rank I R ir X (@res12 Cell proper inclusive weaken rank R U ru X z)
    := path_sigma' ((section_extension_layer11 proper inclusive weaken rank X) I) (excision_square11 z.1)
       (section_extension_layer_path11 proper inclusive weaken rank X inclusion_square z.1 z.2).

  Definition excision12 : IsPullback excision_square12.
  Proof.
    extend_excision 11%nat (@res11 Cell proper inclusive weaken rank) (@res12 Cell proper inclusive weaken rank)
      excision_square11 excision_square12 lifted_square11
      (section_extension_layer11 proper inclusive weaken rank X)
      (section_extension_layer_path11 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_transport11 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_factor11 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_total11 proper inclusive weaken rank X inclusion_square)
      excision11.
  Qed.

  Local Definition lifted_square12 (z : cochain13 proper inclusive weaken rank U X)
    : @res13 Cell proper inclusive weaken rank I L il X (@res13 Cell proper inclusive weaken rank L U lu X z) =
      @res13 Cell proper inclusive weaken rank I R ir X (@res13 Cell proper inclusive weaken rank R U ru X z)
    := path_sigma' ((section_extension_layer12 proper inclusive weaken rank X) I) (excision_square12 z.1)
       (section_extension_layer_path12 proper inclusive weaken rank X inclusion_square z.1 z.2).

  Definition excision13 : IsPullback excision_square13.
  Proof.
    extend_excision 12%nat (@res12 Cell proper inclusive weaken rank) (@res13 Cell proper inclusive weaken rank)
      excision_square12 excision_square13 lifted_square12
      (section_extension_layer12 proper inclusive weaken rank X)
      (section_extension_layer_path12 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_transport12 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_factor12 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_total12 proper inclusive weaken rank X inclusion_square)
      excision12.
  Qed.

  Local Definition lifted_square13 (z : cochain14 proper inclusive weaken rank U X)
    : @res14 Cell proper inclusive weaken rank I L il X (@res14 Cell proper inclusive weaken rank L U lu X z) =
      @res14 Cell proper inclusive weaken rank I R ir X (@res14 Cell proper inclusive weaken rank R U ru X z)
    := path_sigma' ((section_extension_layer13 proper inclusive weaken rank X) I) (excision_square13 z.1)
       (section_extension_layer_path13 proper inclusive weaken rank X inclusion_square z.1 z.2).

  Definition excision14 : IsPullback excision_square14.
  Proof.
    extend_excision 13%nat (@res13 Cell proper inclusive weaken rank) (@res14 Cell proper inclusive weaken rank)
      excision_square13 excision_square14 lifted_square13
      (section_extension_layer13 proper inclusive weaken rank X)
      (section_extension_layer_path13 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_transport13 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_factor13 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_total13 proper inclusive weaken rank X inclusion_square)
      excision13.
  Qed.

  Local Definition lifted_square14 (z : cochain15 proper inclusive weaken rank U X)
    : @res15 Cell proper inclusive weaken rank I L il X (@res15 Cell proper inclusive weaken rank L U lu X z) =
      @res15 Cell proper inclusive weaken rank I R ir X (@res15 Cell proper inclusive weaken rank R U ru X z)
    := path_sigma' ((section_extension_layer14 proper inclusive weaken rank X) I) (excision_square14 z.1)
       (section_extension_layer_path14 proper inclusive weaken rank X inclusion_square z.1 z.2).

  Definition excision15 : IsPullback excision_square15.
  Proof.
    extend_excision 14%nat (@res14 Cell proper inclusive weaken rank) (@res15 Cell proper inclusive weaken rank)
      excision_square14 excision_square15 lifted_square14
      (section_extension_layer14 proper inclusive weaken rank X)
      (section_extension_layer_path14 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_transport14 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_factor14 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_total14 proper inclusive weaken rank X inclusion_square)
      excision14.
  Qed.

  Local Definition lifted_square15 (z : cochain16 proper inclusive weaken rank U X)
    : @res16 Cell proper inclusive weaken rank I L il X (@res16 Cell proper inclusive weaken rank L U lu X z) =
      @res16 Cell proper inclusive weaken rank I R ir X (@res16 Cell proper inclusive weaken rank R U ru X z)
    := path_sigma' ((section_extension_layer15 proper inclusive weaken rank X) I) (excision_square15 z.1)
       (section_extension_layer_path15 proper inclusive weaken rank X inclusion_square z.1 z.2).

  Definition excision16 : IsPullback excision_square16.
  Proof.
    extend_excision 15%nat (@res15 Cell proper inclusive weaken rank) (@res16 Cell proper inclusive weaken rank)
      excision_square15 excision_square16 lifted_square15
      (section_extension_layer15 proper inclusive weaken rank X)
      (section_extension_layer_path15 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_transport15 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_factor15 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_total15 proper inclusive weaken rank X inclusion_square)
      excision15.
  Qed.

  Local Definition lifted_square16 (z : cochain17 proper inclusive weaken rank U X)
    : @res17 Cell proper inclusive weaken rank I L il X (@res17 Cell proper inclusive weaken rank L U lu X z) =
      @res17 Cell proper inclusive weaken rank I R ir X (@res17 Cell proper inclusive weaken rank R U ru X z)
    := path_sigma' ((section_extension_layer16 proper inclusive weaken rank X) I) (excision_square16 z.1)
       (section_extension_layer_path16 proper inclusive weaken rank X inclusion_square z.1 z.2).

  Definition excision17 : IsPullback excision_square17.
  Proof.
    extend_excision 16%nat (@res16 Cell proper inclusive weaken rank) (@res17 Cell proper inclusive weaken rank)
      excision_square16 excision_square17 lifted_square16
      (section_extension_layer16 proper inclusive weaken rank X)
      (section_extension_layer_path16 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_transport16 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_factor16 proper inclusive weaken rank X inclusion_square)
      (section_extension_layer_total16 proper inclusive weaken rank X inclusion_square)
      excision16.
  Qed.
End Descent.
