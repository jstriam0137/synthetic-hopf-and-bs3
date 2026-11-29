From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags Hemisphere.
Require ColoredSectorFaces SectorHemisphere FlagCellRestriction.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SignedExplicitDisks.
Local Definition by_labels_back {P Q:FlagPresentation}(e:P=Q)(t:flag_triangle P)(u:flag_triangle Q)
 (j:transport flag_triangle e t=u)(z:FlagCellRestriction.FlagCellRestriction.source):
 equiv_path _ _ (ap flag_realization e^) (FlagCellRestriction.FlagCellRestriction.include Q u z)
   =FlagCellRestriction.FlagCellRestriction.include P t z.
Proof. destruct e,j. reflexivity. Defined.
Section Flag.
Context `{Univalence}{I S N A:Type} `{IsHSet S}(L:I->Type).
Local Notation P := (signed_axis_presentation I L).
Context (one:IsTrunc 1 (FlagCells.flag_graph P))(hv:IsHSet(flag_vertex P))
 (lab:flag_vertex P->cap_label S)
 (edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap (lab(flag_src P (flag_first P t))) (lab(flag_tgt P (flag_first P t)))
                         (lab(flag_tgt P (flag_last P t)))).
Local Notation elab := (ColoredCaps.ColoredCaps.elab P lab).
Local Notation D := (ColoredCaps.ColoredCaps.disk elab).
Local Notation X := (ColoredCaps.ColoredCaps.disk lab).
Local Notation F := (ColoredCaps.ColoredCaps.pole_faces P lab edge face).
Local Notation l := (ColoredCaps.ColoredCaps.vl P lab).
Local Notation r := (ColoredCaps.ColoredCaps.vr P lab edge).
Local Notation a := (ColoredCaps.ColoredCaps.al P lab).
Local Notation b := (ColoredCaps.ColoredCaps.ar P lab edge).
Local Notation u := (ColoredCaps.ColoredCaps.ta P lab edge face).
Local Notation v := (ColoredCaps.ColoredCaps.tb P lab edge face).
Local Notation w := (ColoredCaps.ColoredCaps.tc P lab edge face).
Local Notation p := (ColoredCaps.ColoredCaps.p01 P lab edge face).
Local Notation q := (ColoredCaps.ColoredCaps.p12 P lab edge face).
Local Notation h := (ColoredCaps.ColoredCaps.p23 P lab edge face).
Local Notation bd := (CapGluing.CapGluing.cap_boundary l r X D a b F u v w p q h).
Local Notation K := (ColoredCaps.ColoredCaps.sorted P lab edge face).
Local Notation Kc := (ColoredCaps.ColoredCaps.sorted_cap P lab edge face).
Local Notation peq := (ColoredCaps.ColoredCaps.sorted_eq P hv lab edge face).
Context (sx:S)(f:F sx).
Local Notation sf := (@exist S F sx f).
Local Notation obj := (FlagCellRestriction.FlagCellRestriction.include P f.1).
Local Notation sort := (CapExplicitFlags.CapExplicitFlags.reindex l r X D a b F u v w p q h).
Local Notation raw := (CapCellChart.CapCellChart.attach_chart l r X D a b F bd).
Local Notation cell := (CapClosedFace.CapClosedFace.include_face l r X D a b F bd sx f).
Definition chart := raw o sort o equiv_path _ _ (ap flag_realization peq^).
Definition chart_on_flag : chart o obj == raw o cell.
Proof.
 intro z. refine (ap raw (ap sort (by_labels_back peq sf f.1 _ z) @ _) ).
 - exact (CapIncidenceLabels.CapIncidenceLabels.sorted_triangle L hv lab edge face sf).
 - exact (FlagCellRestriction.FlagCellRestriction.reindexed_disk l r X D a b F u v w p q h sx f z).
Defined.
Context (read:Coeq l r->Join N A)(north:N)(half:AngularSector.AngularSector.sector l r read (joinl north)).
Local Notation m := (ColoredSectorFaces.ColoredSectorFaces.marks P lab edge read (joinl north) half).
Context (v0:m(flag_src P(flag_first P f.1)))(v1:m(flag_tgt P(flag_first P f.1)))
 (v2:m(flag_tgt P(flag_last P f.1))).
Local Notation disk := (ColoredSectorFaces.ColoredSectorFaces.disk P lab edge face sx f read (joinl north) half v0 v1 v2).
Local Notation forget := (AngularCapLift.AngularCapLift.map read (joinl north)).
Local Definition in_flag (z:FlagCellRestriction.FlagCellRestriction.source):
 functor_join (fun _:Unit=>sx) forget (disk z)=chart (obj z) :=
  ColoredSectorFaces.ColoredSectorFaces.agreement P lab edge face sx f read (joinl north) half v0 v1 v2 z @ (chart_on_flag z)^.
Definition geometric_cell := SectorHemisphere.SectorHemisphere.projects north sx read (chart o obj) disk in_flag.
End Flag.
End SignedExplicitDisks.
