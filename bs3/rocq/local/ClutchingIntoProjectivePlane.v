From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import HSpace Hopf Suspension Join Cofiber.
From HoTT.Spaces Require Import Spheres.
From HoTT.Colimits Require Import Pushout.
Require QuaternionicProjectiveSpace HopfPlaneClutching OctonionicHopf ClutchingLine.

Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module ClutchingIntoProjectivePlane.
Module Q:=QuaternionicProjectiveSpace.QuaternionicProjectiveSpace.
Module H:=HopfPlaneClutching.HopfPlaneClutching.

Section Plane.
  Context `{Univalence} {A B:pType} `{IsHSpace A} `{forall a:A,IsEquiv (a *.)}.
  Context (e:A <~>* loops B) (product:forall a x,e(a*x)=e a@e x).
  Let P:=hopf_construction A.
  Let projection:=@pr1 (psusp A) P.
  Let principal:=Q.principal B 1.
  Let project:=@pr1 (Q.HP B 1) principal.

  Definition line:psusp A <~> Q.HP B 1:=ClutchingLine.ClutchingLine.line e.

  Definition line_fiber (b:psusp A):P b <~> principal (line b):=
    equiv_transport (fun x:B=>point B=x) (ClutchingLine.ClutchingLine.over e b)^
    oE H.read e product b.

  Definition total:sig P <~> sig principal:=equiv_functor_sigma' line line_fiber.

  (** Identifying the two bundle projections gives an equivalence on their
      attaching cofibers. Its restriction to the bottom cell is the line
      equivalence, with trivialization at the new vertex. *)
  Local Definition attach:Cofiber projection <~> Cofiber project:=
    @equiv_pushout _ _ _ projection (const_tt (sig P)) _ _ _ project (const_tt (sig principal))
      total line (equiv_idmap _) (fun _=>1) (fun _=>1).
  Definition map_to_plane:Cofiber projection <~> Q.HP B 2:=(Q.successor B 1)^-1 oE attach.
  Definition bundle (x:Cofiber projection):=Q.principal B 2 (map_to_plane x).

  Definition extends (z:psusp A):P z <~> bundle (cofib projection z):=
    equiv_transport (Q.principal B 2) (eissect (Q.successor B 1) (Q.inclusion B 1 (line z)))^
    oE line_fiber z.
  Local Definition vertex:Q.HP B 2:=(point B;joinr 1).
  Definition vertex_chart:bundle (cf_apex projection) <~> A:=
    (pointed_equiv_equiv e)^-1 oE equiv_transport (Q.principal B 2) (eissect (Q.successor B 1) vertex).

  Definition associator:Associative (@hspace_op A _):=
    H.associator A bundle extends vertex_chart.
End Plane.

(** This Cayley–Dickson multiplication uses the associator extracted from
    the displayed extension of the quaternionic Hopf bundle. *)
Section Octonions.
  Context `{Univalence} {B:pType} (e:psphere 3 <~>* loops B)
    (m:IsHSpace (psphere 3)) (product:forall a x,e(@hspace_op _ m a x)=e a@e x).
  Local Existing Instance m.

  Definition octonion_projection:psphere 15 ->* psphere 8:=
    OctonionicHopf.OctonionicHopf.projection e m product (associator e product).
  Definition octonion_fiber:pfiber octonion_projection <~>* psphere 7:=
    OctonionicHopf.OctonionicHopf.fiber e m product (associator e product).
End Octonions.
End ClutchingIntoProjectivePlane.
