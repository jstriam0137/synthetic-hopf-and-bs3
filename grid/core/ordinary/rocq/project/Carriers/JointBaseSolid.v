(** The bottom joint matching law on a nested pair of target regions.
    The identity system uses the exact rc10 of the comparison tower. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Carriers.JointComparisons3 Carriers.CollageBase Cochains.GradedSections
  Cochains.CochainMatching Cochains.Regions Cochains.SectionExpansion.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Section Solid.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D)
    (B : C -> DecidableRegion (coll_tl G)) (X : Type0) (ident : forall p, coll_tl G p p).
  Local Notation pr := (coll_tf G).
  Local Notation le := (coll_tl G).
  Local Notation weak := (coll_tw G).
  Local Notation rank := (coll_dim G).
  Local Notation T := (coll_target G).
  Context (U : C -> Type0) (V W : DecidableRegion le) (inc : region_inclusion V W).
  Local Notation both := (fun d => (region_member V d * region_member W d)%type).
  Local Notation co := (cochain10 pr le weak rank both X).
  Local Notation cv := (@const10 D pr le weak rank (region_member V) X).
  Local Notation cn := (@const10 D pr le weak rank both X).
  Local Notation R := (rel10 pr le weak rank both (@paths@{Set} X)).
  Definition joint_intersection_unit (solid : IsEquiv cv) : IsEquiv cn.
  Proof.
    pose (proj := fun (d : D) (h : both d) => fst h).
    assert (e : IsEquiv (@res10 D pr le weak rank both (region_member V) proj X)).
    { refine (relative_restriction10 pr le weak rank both (region_member V) proj _ X _).
      - intro p. apply (certificate_decision le both ident).
        + intros q t v h. exact (region_closed V q t v (fst h),region_closed W q t v (snd h)).
        + exact (@decidable_prod _ _ (region_decision V p) (region_decision W p)).
      - apply same_lower_cells. intros p r u q h. exact (u q h,inc q (u q h)). }
    exact (@isequiv_compose _ _ _ cv solid (@res10 D pr le weak rank both (region_member V) proj X) e).
  Defined.
  Definition joint_nested_base (solid : IsEquiv cv) (x y : X) :
    IsEquiv (@joint_const0 C D G B X U V W x y).
  Proof.
    revert y. apply isequiv_from_functor_sigma.
    assert (total : Contr {y : X & R (cn x) (cn y)}).
    { refine (contr_equiv' {t : co & R (cn x) t} _
       (Contr0 := functional10 pr le weak rank (@paths@{Set} X) (fun y => contr_basedpaths y) both (cn x))).
      exact (equiv_inverse (equiv_functor_sigma' (Build_Equiv _ _ cn (joint_intersection_unit solid))
        (fun _ => equiv_idmap _))). }
    exact (@isequiv_contr_contr _ _ (contr_basedpaths x) total _).
  Defined.
End Solid.
