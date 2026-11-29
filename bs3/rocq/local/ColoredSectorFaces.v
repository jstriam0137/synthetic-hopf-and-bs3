From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells Hemisphere.
Require ColoredCaps SectorCapFaces.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module ColoredSectorFaces.
Local Notation sector := AngularSector.AngularSector.sector.
Section Flag.
Context `{Univalence} {S Y:Type} `{IsHSet S}(P:FlagPresentation)
 (lab:flag_vertex P->cap_label S)
 (edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap (lab(flag_src P (flag_first P t))) (lab(flag_tgt P (flag_first P t)))
                         (lab(flag_tgt P (flag_last P t)))).
Local Notation V := (ColoredCaps.ColoredCaps.zero lab).
Local Notation elab := (ColoredCaps.ColoredCaps.elab P lab).
Local Notation D := (ColoredCaps.ColoredCaps.disk elab).
Local Notation X := (ColoredCaps.ColoredCaps.disk lab).
Local Notation F := (ColoredCaps.ColoredCaps.pole_faces P lab edge face).
Local Notation l := (ColoredCaps.ColoredCaps.vl P lab).
Local Notation r := (ColoredCaps.ColoredCaps.vr P lab edge).
Local Notation a := (ColoredCaps.ColoredCaps.al P lab).
Local Notation b := (ColoredCaps.ColoredCaps.ar P lab edge).
Local Notation fst_edge := (ColoredCaps.ColoredCaps.ta P lab edge face).
Local Notation snd_edge := (ColoredCaps.ColoredCaps.tb P lab edge face).
Local Notation outer := (ColoredCaps.ColoredCaps.tc P lab edge face).
Local Notation p := (ColoredCaps.ColoredCaps.p01 P lab edge face).
Local Notation q := (ColoredCaps.ColoredCaps.p12 P lab edge face).
Local Notation h := (ColoredCaps.ColoredCaps.p23 P lab edge face).
Local Notation bd := (CapGluing.CapGluing.cap_boundary l r X D a b F fst_edge snd_edge outer p q h).
Context (s:S)(t:F s)(read:Coeq l r->Y)(north:Y)(half:sector l r read north).
Local Notation lc := (CapGluing.CapGluing.start l (a s)).
Local Notation rc := (CapGluing.CapGluing.finish r (b s)).
Local Notation m := (SectorCapFaces.SectorCapFaces.member l r X s read north half).
Local Notation member := (AngularSector.AngularSector.member half).
Definition marks (v:flag_vertex P) := forall z:V,z.1=v->member z.
Context (v0:marks(flag_src P (flag_first P t.1)))(v1:marks(flag_tgt P (flag_first P t.1)))
        (v2:marks(flag_tgt P (flag_last P t.1))).
Local Definition inside (u:V+X s)(v:flag_vertex P)(eq:ColoredCaps.ColoredCaps.erase lab s u=v)(data:marks v) : m u.
Proof. destruct u as [z|z]; [exact (data z eq)|exact tt]. Defined.
Local Notation e0 := (fst_edge s t).
Local Notation e1 := (snd_edge s t).
Local Notation e2 := (outer s t).
Local Notation member0 := (inside (lc e0) _ (ColoredCaps.ColoredCaps.cl P lab s e0 @
  ap (flag_src P) (ColoredCaps.ColoredCaps.ea P lab edge face s t)) v0).
Local Notation member1 := (inside (rc e0) _ (ColoredCaps.ColoredCaps.cr P lab edge s e0 @
  ap (flag_tgt P) (ColoredCaps.ColoredCaps.ea P lab edge face s t)) v1).
Local Notation member2 := (inside (rc e1) _ (ColoredCaps.ColoredCaps.cr P lab edge s e1 @
  ap (flag_tgt P) (ColoredCaps.ColoredCaps.eb P lab edge face s t)) v2).
Local Notation curve := (SectorCapFaces.SectorCapFaces.boundary l r X D a b s read north half
 e0 e1 e2 (p s t) (q s t) (h s t) member0 member1 member2).
Local Notation k := (AngularCapLift.AngularCapLift.map read north).
Definition disk := CapClosedFace.CapClosedFace.small_face l r X D a b s k curve.
Definition agreement := CapClosedFace.CapClosedFace.face_agrees l r X D a b F bd s t k curve
 (SectorCapFaces.SectorCapFaces.boundary_agrees l r X D a b s read north half
  e0 e1 e2 (p s t) (q s t) (h s t) member0 member1 member2).
End Flag.
End ColoredSectorFaces.
