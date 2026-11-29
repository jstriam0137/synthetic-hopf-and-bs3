(** Global reading for h-set coefficients. The projection to vertex-box
    sections is injective because every later matching condition, for
    these coefficients, is a product of paths in a proved h-set. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Cochains.SectionRestriction
  Cochains.RegionCovers Carriers.CarrierRestrictionData2 Carriers.CarrierExtensionData2
  Carriers.CarrierExtensionData3 Carriers.CarrierLayer4 Foundations.NormalizedMaps Cochains.EqualizerInput
  Carriers.ExtensionData.Image4 Carriers.SetCarrier4 Carriers.SuppliedCarrierTower.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Record SetObservation {A B : Type} (observe : A -> B) := {
  observation_set : IsHSet A;
  observation_injective : forall x y, observe x = observe y -> x = y
}.
Arguments observation_set {_ _ _} _.
Arguments observation_injective {_ _ _} _ _ _ _.

Definition observation_identity {A : Type} (setA : IsHSet A) : SetObservation (fun a : A => a) :=
  {| observation_set := setA; observation_injective := fun x y e => e |}.

Definition observation_subtype `{Funext} {A B : Type} (observe : A -> B) (previous : SetObservation observe)
  (P : A -> Type) (propP : forall a, IsHProp (P a)) : SetObservation (fun z : sig P => observe z.1).
Proof.
  pose (setA := observation_set previous).
  refine {| observation_set := _; observation_injective := _ |}.
  intros x y q. apply path_sigma_hprop. exact (observation_injective previous _ _ q).
Defined.

Definition extend_set_map {X S A : Type} (unit : X -> S) (c : X -> A)
  (P : A -> Type) (propP : forall a, IsHProp (P a)) (values : forall x, P (c x))
  (f : NormalizedMap unit c) (fill : forall s, P (f.1 s)) :
  NormalizedMap unit (fun x => (c x; values x)) :=
  (fun s => (f.1 s;fill s); fun x => path_sigma_hprop
    ((c x; values x) : sig P) ((f.1 (unit x); fill (unit x)) : sig P) (f.2 x)).

Section Global.
  Context `{Funext} {C D : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (tf tl : D -> D -> Type0)
    (tw : forall p q, tf p q -> tl p q) (dim : D -> nat)
    (T : C -> DecidableRegion tl)
    (inside : forall q p, pr q p -> region_inclusion (T q) (T p)) (X : Type0)
    (setX : IsHSet X)
    (solid : forall p, IsEquiv (@const17 D tf tl tw dim (region_member (T p)) X)).
  Local Existing Instance setX.
  Local Notation Reg := (C -> Type0).
  Local Notation one V := (@const17 D tf tl tw dim (region_member V) X).
  Local Notation Below := (proper_region pr).
  Local Notation im := (CarrierImage tl T).
  Local Notation env1 := (CarrierEnv1 tf tl tw dim T X).
  Local Notation env2 := (CarrierEnv2 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation env3 := (CarrierEnv3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation env4 := (CarrierEnv4 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation const1 := (const_env1 tf tl tw dim T X).
  Local Notation const4 := (const_env4 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation restrict4 := (restrict_env4 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation loc4 := (local4 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation part1 := (make_env1 tf tl tw dim T X).
  Local Notation part4 := (fourth_hset_image pr le weak rank ident tf tl tw dim T inside X setX solid).
  Local Definition res {U V : DecidableRegion tl} (j : region_inclusion U V) :=
    restrict_region_sections17 tf tl tw dim X j.

  Local Instance room_set p : IsHSet (region_sections17 tf tl tw dim X (T p)) :=
    istrunc_equiv_istrunc X (Build_Equiv _ _ (one (T p)) (solid p)).
  Local Instance env1_set U : IsHSet (env1 U).
  Proof. unfold CarrierEnv1. exact _. Defined.
  Local Definition observe2 U : SetObservation (fun e : env2 U => e.1) :=
    observation_subtype idmap (observation_identity (env1_set U)) _ (fun _ => _).
  Local Instance env2_set U : IsHSet (env2 U) := observation_set (observe2 U).
  Local Definition observe3 U : SetObservation (fun e : env3 U => e.1.1) :=
    observation_subtype _ (observe2 U) _ (fun _ => _).
  Local Instance env3_set U : IsHSet (env3 U) := observation_set (observe3 U).
  Local Definition observe4 U : SetObservation (fun e : env4 U => e.1.1.1) :=
    observation_subtype _ (observe3 U) _ (fun _ => _).
  Local Instance env4_set U : IsHSet (env4 U) := observation_set (observe4 U).

  Local Definition local_match U V (i : im U V) (s : region_sections17 tf tl tw dim X V)
    p (u : certificate le U p) {A : Type0} (ca : X -> A)
    (v : A -> env1 (Below p)) (obs : SetObservation v)
    (constants : forall x, const1 (Below p) x = v (ca x))
    (local : NormalizedMap (one (T p)) ca)
    (a : A) (underlying : v a = part1 (Below p) V (direct_image pr le weak tl T i u) s) :
    a = local.1 (res (cell_image le ident tl T i u) s).
  Proof.
    apply (observation_injective obs).
    refine (underlying @ _).
    pose (j := cell_image le ident tl T i u).
    refine (ap (fun k => part1 (Below p) V k s) (path_ishprop _
      (compose_image tl T j (inside_image pr tl T inside p))) @ _).
    pose (compare := compare_normalized (Build_Equiv _ _ (one (T p)) (solid p))
      (const1 (Below p)) (local_env1_pair pr tf tl tw dim T inside X p)
      (compose_normalized (one (T p)) ca (const1 (Below p)) local (v;constants))).
    exact (ap (fun h => h.1 (res j s)) compare).
  Defined.

  Local Notation env5 := (E5 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation const5 := (c5 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation restrict5 := (r5 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation loc5 := (local5 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Definition observe5 U : SetObservation (fun e : env5 U => e.1.1.1.1) :=
    observation_subtype _ (observe4 U) _ (fun _ => _).
  Local Instance env5_set U : IsHSet (env5 U) := observation_set (observe5 U).
  Definition part5 U V (i : im U V) : NormalizedMap (one V) (const5 U) :=
    extend_set_map (one V) (const4 U) _ (fun _ => _) _ (part4 U V i)
      (fun s (z : tower_index le rank 4 U) => local_match U V i s z.1 z.2.2
        (const4 (Below z.1)) _ (observe4 (Below z.1)) (fun _ => idpath) (loc4 z.1)
        (restrict4 (include_faces pr le weak z.2.2) ((part4 U V i).1 s)) idpath).

  Local Notation env6 := (E6 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation const6 := (c6 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation restrict6 := (r6 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation loc6 := (local6 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Definition observe6 U : SetObservation (fun e : env6 U => e.1.1.1.1.1) :=
    observation_subtype _ (observe5 U) _ (fun _ => _).
  Local Instance env6_set U : IsHSet (env6 U) := observation_set (observe6 U).
  Definition part6 U V (i : im U V) : NormalizedMap (one V) (const6 U) :=
    extend_set_map (one V) (const5 U) _ (fun _ => _) _ (part5 U V i)
      (fun s (z : tower_index le rank 5 U) => local_match U V i s z.1 z.2.2
        (const5 (Below z.1)) _ (observe5 (Below z.1)) (fun _ => idpath) (loc5 z.1)
        (restrict5 (include_faces pr le weak z.2.2) ((part5 U V i).1 s)) idpath).

  Local Notation env7 := (E7 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation const7 := (c7 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation restrict7 := (r7 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation loc7 := (local7 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Definition observe7 U : SetObservation (fun e : env7 U => e.1.1.1.1.1.1) :=
    observation_subtype _ (observe6 U) _ (fun _ => _).
  Local Instance env7_set U : IsHSet (env7 U) := observation_set (observe7 U).
  Definition part7 U V (i : im U V) : NormalizedMap (one V) (const7 U) :=
    extend_set_map (one V) (const6 U) _ (fun _ => _) _ (part6 U V i)
      (fun s (z : tower_index le rank 6 U) => local_match U V i s z.1 z.2.2
        (const6 (Below z.1)) _ (observe6 (Below z.1)) (fun _ => idpath) (loc6 z.1)
        (restrict6 (include_faces pr le weak z.2.2) ((part6 U V i).1 s)) idpath).

  Local Notation env8 := (E8 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation const8 := (c8 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation restrict8 := (r8 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation loc8 := (local8 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Definition observe8 U : SetObservation (fun e : env8 U => e.1.1.1.1.1.1.1) :=
    observation_subtype _ (observe7 U) _ (fun _ => _).
  Local Instance env8_set U : IsHSet (env8 U) := observation_set (observe8 U).
  Definition part8 U V (i : im U V) : NormalizedMap (one V) (const8 U) :=
    extend_set_map (one V) (const7 U) _ (fun _ => _) _ (part7 U V i)
      (fun s (z : tower_index le rank 7 U) => local_match U V i s z.1 z.2.2
        (const7 (Below z.1)) _ (observe7 (Below z.1)) (fun _ => idpath) (loc7 z.1)
        (restrict7 (include_faces pr le weak z.2.2) ((part7 U V i).1 s)) idpath).

  Local Notation env9 := (E9 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation const9 := (c9 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation restrict9 := (r9 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation loc9 := (local9 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Definition observe9 U : SetObservation (fun e : env9 U => e.1.1.1.1.1.1.1.1) :=
    observation_subtype _ (observe8 U) _ (fun _ => _).
  Local Instance env9_set U : IsHSet (env9 U) := observation_set (observe9 U).
  Definition part9 U V (i : im U V) : NormalizedMap (one V) (const9 U) :=
    extend_set_map (one V) (const8 U) _ (fun _ => _) _ (part8 U V i)
      (fun s (z : tower_index le rank 8 U) => local_match U V i s z.1 z.2.2
        (const8 (Below z.1)) _ (observe8 (Below z.1)) (fun _ => idpath) (loc8 z.1)
        (restrict8 (include_faces pr le weak z.2.2) ((part8 U V i).1 s)) idpath).

  Local Notation env10 := (E10 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation const10 := (c10 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation restrict10 := (r10 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation loc10 := (local10 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Definition observe10 U : SetObservation (fun e : env10 U => e.1.1.1.1.1.1.1.1.1) :=
    observation_subtype _ (observe9 U) _ (fun _ => _).
  Local Instance env10_set U : IsHSet (env10 U) := observation_set (observe10 U).
  Definition part10 U V (i : im U V) : NormalizedMap (one V) (const10 U) :=
    extend_set_map (one V) (const9 U) _ (fun _ => _) _ (part9 U V i)
      (fun s (z : tower_index le rank 9 U) => local_match U V i s z.1 z.2.2
        (const9 (Below z.1)) _ (observe9 (Below z.1)) (fun _ => idpath) (loc9 z.1)
        (restrict9 (include_faces pr le weak z.2.2) ((part9 U V i).1 s)) idpath).

  Local Notation env11 := (E11 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation const11 := (c11 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation restrict11 := (r11 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation loc11 := (local11 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Definition observe11 U : SetObservation (fun e : env11 U => e.1.1.1.1.1.1.1.1.1.1) :=
    observation_subtype _ (observe10 U) _ (fun _ => _).
  Local Instance env11_set U : IsHSet (env11 U) := observation_set (observe11 U).
  Definition part11 U V (i : im U V) : NormalizedMap (one V) (const11 U) :=
    extend_set_map (one V) (const10 U) _ (fun _ => _) _ (part10 U V i)
      (fun s (z : tower_index le rank 10 U) => local_match U V i s z.1 z.2.2
        (const10 (Below z.1)) _ (observe10 (Below z.1)) (fun _ => idpath) (loc10 z.1)
        (restrict10 (include_faces pr le weak z.2.2) ((part10 U V i).1 s)) idpath).

  Local Notation env12 := (E12 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation const12 := (c12 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation restrict12 := (r12 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation loc12 := (local12 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Definition observe12 U : SetObservation (fun e : env12 U => e.1.1.1.1.1.1.1.1.1.1.1) :=
    observation_subtype _ (observe11 U) _ (fun _ => _).
  Local Instance env12_set U : IsHSet (env12 U) := observation_set (observe12 U).
  Definition part12 U V (i : im U V) : NormalizedMap (one V) (const12 U) :=
    extend_set_map (one V) (const11 U) _ (fun _ => _) _ (part11 U V i)
      (fun s (z : tower_index le rank 11 U) => local_match U V i s z.1 z.2.2
        (const11 (Below z.1)) _ (observe11 (Below z.1)) (fun _ => idpath) (loc11 z.1)
        (restrict11 (include_faces pr le weak z.2.2) ((part11 U V i).1 s)) idpath).

  Local Notation env13 := (E13 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation const13 := (c13 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation restrict13 := (r13 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation loc13 := (local13 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Definition observe13 U : SetObservation (fun e : env13 U => e.1.1.1.1.1.1.1.1.1.1.1.1) :=
    observation_subtype _ (observe12 U) _ (fun _ => _).
  Local Instance env13_set U : IsHSet (env13 U) := observation_set (observe13 U).
  Definition part13 U V (i : im U V) : NormalizedMap (one V) (const13 U) :=
    extend_set_map (one V) (const12 U) _ (fun _ => _) _ (part12 U V i)
      (fun s (z : tower_index le rank 12 U) => local_match U V i s z.1 z.2.2
        (const12 (Below z.1)) _ (observe12 (Below z.1)) (fun _ => idpath) (loc12 z.1)
        (restrict12 (include_faces pr le weak z.2.2) ((part12 U V i).1 s)) idpath).

  Local Notation env14 := (E14 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation const14 := (c14 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation restrict14 := (r14 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation loc14 := (local14 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Definition observe14 U : SetObservation (fun e : env14 U => e.1.1.1.1.1.1.1.1.1.1.1.1.1) :=
    observation_subtype _ (observe13 U) _ (fun _ => _).
  Local Instance env14_set U : IsHSet (env14 U) := observation_set (observe14 U).
  Definition part14 U V (i : im U V) : NormalizedMap (one V) (const14 U) :=
    extend_set_map (one V) (const13 U) _ (fun _ => _) _ (part13 U V i)
      (fun s (z : tower_index le rank 13 U) => local_match U V i s z.1 z.2.2
        (const13 (Below z.1)) _ (observe13 (Below z.1)) (fun _ => idpath) (loc13 z.1)
        (restrict13 (include_faces pr le weak z.2.2) ((part13 U V i).1 s)) idpath).

  Local Notation env15 := (E15 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation const15 := (c15 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation restrict15 := (r15 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation loc15 := (local15 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Definition observe15 U : SetObservation (fun e : env15 U => e.1.1.1.1.1.1.1.1.1.1.1.1.1.1) :=
    observation_subtype _ (observe14 U) _ (fun _ => _).
  Local Instance env15_set U : IsHSet (env15 U) := observation_set (observe15 U).
  Definition part15 U V (i : im U V) : NormalizedMap (one V) (const15 U) :=
    extend_set_map (one V) (const14 U) _ (fun _ => _) _ (part14 U V i)
      (fun s (z : tower_index le rank 14 U) => local_match U V i s z.1 z.2.2
        (const14 (Below z.1)) _ (observe14 (Below z.1)) (fun _ => idpath) (loc14 z.1)
        (restrict14 (include_faces pr le weak z.2.2) ((part14 U V i).1 s)) idpath).

  Definition set_carrier15_source {U V : Reg} (j : forall p, U p -> V p) W (i : im V W) :
    compose_normalized (one W) (const15 V) (const15 U) (part15 V W i)
      (restrict15 j;fun _ => idpath) = part15 U W (restrict_image tl T j i).
  Proof.
    apply (normalized_hset_path (one W) (const15 U)). intro s.
    apply (observation_injective (observe15 U)). reflexivity.
  Defined.
  Definition set_carrier15_ambient U {V W} (j : region_inclusion V W) (i : im U V) :
    pull_normalized (res j) (one W) (const15 U) (part15 U V i)
      = part15 U W (compose_image tl T j i).
  Proof.
    apply (normalized_hset_path (one W) (const15 U)). intro s.
    apply (observation_injective (observe15 U)). reflexivity.
  Defined.
  Definition canonical_set_reader15 U V (i : im U V) :
    NormalizedMap (one V) (@Carriers.OctonionCarrierCore.const15 C pr le weak rank U X) :=
    compose_normalized (one V) (const15 U) _ (part15 U V i)
      (supplied_reader15 pr le weak rank ident tf tl tw dim T inside X solid U).
End Global.


