(** Source and ambient naturality of the entire normalized environment. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.SectionRestriction
  Cochains.RegionCovers Carriers.CarrierRestrictionData2 Carriers.CarrierExtensionData2
  Foundations.NormalizedMaps Foundations.NormalizedPaths.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Definition ap_sigma_vertical {A B : Type} {P : A -> Type} {Q : B -> Type}
  (f : A -> B) (g : forall a, P a -> Q (f a)) (a : A) {u v : P a} (p : u = v)
  : ap (functor_sigma f g) (path_sigma' P 1 p)
    = path_sigma' Q 1 (ap (g a) p).
Proof. destruct p. reflexivity. Defined.

Definition ap_forall3_reindex `{Funext} {I : Type} {A : I -> Type}
  {B C : forall i, A i -> Type} {D : I -> Type}
  (k : forall i a, C i a -> B i a)
  (f g : forall i a, B i a -> D i) (h : forall i a b, f i a b = g i a b)
  : ap (fun q i a c => q i a (k i a c))
      (path_forall _ _ (fun i => path_forall _ _ (fun a => path_forall _ _ (h i a))))
    = path_forall _ _ (fun i => path_forall _ _ (fun a => path_forall _ _
        (fun c => h i a (k i a c)))).
Proof.
  refine (ap_functor_forall idmap
    (fun i (q : forall a, B i a -> D i) a c => q a (k i a c)) _ _ _ @ _).
  apply ap. apply path_forall. intro i.
  refine (ap_functor_forall idmap
    (fun a (q : B i a -> D i) c => q (k i a c)) _ _ _ @ _).
  apply ap. apply path_forall. intro a.
  refine (ap_functor_forall (k i a) (fun _ => idmap) _ _ _ @ _).
  apply ap. apply path_forall. intro c. apply ap_idmap.
Defined.

Section Naturality.
  Context `{Funext} {C D : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (tf tl : D -> D -> Type0)
    (tw : forall p q, tf p q -> tl p q) (dim : D -> nat)
    (T : C -> DecidableRegion tl)
    (inside : forall q p, pr q p -> region_inclusion (T q) (T p)) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Ambient := (DecidableRegion tl).
  Local Notation Sec V := (region_sections17 tf tl tw dim X V : Type0).
  Local Notation one V := (@const17 D tf tl tw dim (region_member V) X).
  Local Notation Program2 := (CarrierProgram2 pr le weak rank ident tl T inside).
  Local Notation re1 := (restrict_env1 tf tl tw dim T X).
  Local Notation re2 := (restrict_env2 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce2 := (const_env2 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation make2 := (make_env2 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation keep2 := (make_env2_constant pr le weak rank ident tf tl tw dim T inside X).
  Local Notation pair2 := (make_env2_pair pr le weak rank ident tf tl tw dim T inside X).
  Local Notation rp2 := (restrict_program2 pr le weak rank ident tl T inside).
  Local Notation mp2 := (map_program2 pr le weak rank ident tl T inside).
  Local Definition res {U V : Ambient} (j : region_inclusion U V) : Sec V -> Sec U :=
    restrict_region_sections17 tf tl tw dim X j.

  Definition make_env2_source {U V : Reg} (j : forall p, U p -> V p)
    (W : Ambient) (program : Program2 V W) (s : Sec W)
    : re2 j (make2 V W program s) = make2 U W (rp2 j program) s := idpath.

  Definition source_env2_normalization {U V : Reg} (j : forall p, U p -> V p)
    (W : Ambient) (program : Program2 V W) (x : X)
    : ap (re2 j) (keep2 V W program x) = keep2 U W (rp2 j program) x.
  Proof.
    unfold make_env2_constant, restrict_env2.
    refine (ap_sigma_vertical (re1 j)
      (fun e q p r u => q p r (map_certificate le j u)) _ _ @ _).
    apply ap. exact (@ap_forall3_reindex H C (fun p => rank p = 1%nat)
      (fun p _ => certificate le V p) (fun p _ => certificate le U p)
      (fun p => @paths@{Set} (CarrierEnv1 tf tl tw dim T X (proper_region pr p))
        (const_env1 tf tl tw dim T X (proper_region pr p) x)
        (const_env1 tf tl tw dim T X (proper_region pr p) x))
      (fun p _ => map_certificate le j) _ _ _).
  Defined.

  Definition restrict_env2_pair {U V : Reg} (j : forall p, U p -> V p)
    : NormalizedMap (ce2 V) (ce2 U) := (re2 j; fun _ => idpath).

  Definition make_env2_source_pair {U V : Reg} (j : forall p, U p -> V p)
    (W : Ambient) (program : Program2 V W)
    : compose_normalized (one W) (ce2 V) (ce2 U) (pair2 V W program) (restrict_env2_pair j)
      = pair2 U W (rp2 j program).
  Proof.
    apply (path_sigma' _ 1). apply path_forall. intro x.
    exact (concat_1p _ @ source_env2_normalization j W program x).
  Defined.

  Definition make_env2_ambient (U : Reg) {V W : Ambient} (j : region_inclusion V W)
    (program : Program2 U V) (s : Sec W)
    : make2 U V program (res j s) = make2 U W (mp2 j program) s.
  Proof.
    apply (path_sigma' _ 1).
    apply path_forall. intro p. apply path_forall. intro r. apply path_forall. intro u.
    exact (ap_compose (compose_image tl T j)
      (fun image => make_env1 tf tl tw dim T X (proper_region pr p) W image s)
      (program.2 p r u)).
  Defined.

  Definition ambient_env2_normalization (U : Reg) {V W : Ambient} (j : region_inclusion V W)
    (program : Program2 U V) (x : X)
    : keep2 U V program x @ make_env2_ambient U j program (one W x)
      = keep2 U W (mp2 j program) x.
  Proof.
    unfold make_env2_ambient, make_env2_constant.
    refine (path_sigma_vertical_pp _ _ @ _). apply ap.
    refine (path_forall3_pp _ _ _ _ _ @ _).
    apply ap. apply path_forall. intro p.
    apply ap. apply path_forall. intro r.
    apply ap. apply path_forall. intro u.
    exact (ap_const_composition (compose_image tl T j) (program.2 p r u)
      (const_env1 tf tl tw dim T X (proper_region pr p) x)).
  Defined.

  Definition make_env2_ambient_pair (U : Reg) {V W : Ambient} (j : region_inclusion V W)
    (program : Program2 U V)
    : (fun s => make2 U V program (res j s); keep2 U V program)
        = pair2 U W (mp2 j program)
      :> NormalizedMap (one W) (ce2 U).
  Proof.
    refine (path_normalized_map (one W) (ce2 U)
      (fun s => make2 U V program (res j s); keep2 U V program)
      (pair2 U W (mp2 j program)) (make_env2_ambient U j program) _).
    exact (ambient_env2_normalization U j program).
  Defined.
End Naturality.


