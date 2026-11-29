(** The bounded source section backend names each cochain height separately.
    All successor stages below instantiate one template.  A local maker
    has contractible normalized-map space by the given box equivalence.
    Global environments, when needed, must be produced separately. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Carriers.CarrierExtension Cochains.SectionRestriction
  Cochains.RegionCovers Carriers.CarrierRestrictionData2 Carriers.CarrierExtensionData2
  Carriers.CarrierExtensionData3 Carriers.CarrierEvaluation2 Carriers.CarrierEvaluation3
  Carriers.CarrierLayer4 Foundations.NormalizedMaps Cochains.LocalDomain Cochains.RelationPaths
  Carriers.ExtensionData.Image4.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Tower.
  Context `{Funext} {C D : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (tf tl : D -> D -> Type0)
    (tw : forall p q, tf p q -> tl p q) (dim : D -> nat)
    (T : C -> DecidableRegion tl)
    (inside : forall q p, pr q p -> region_inclusion (T q) (T p)) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D tf tl tw dim (region_member (T p)) X)).
  Local Notation Reg := (C -> Type0).
  Local Notation Below := (proper_region pr).
  Local Notation one V := (@const17 D tf tl tw dim (region_member V) X).
  Local Notation boxunit := (carrier_unit tf tl tw dim T X solid).
  Local Notation E4 := (CarrierEnv4 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation c4 := (const_env4 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation r4 := (restrict_env4 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation M4 := (CarrierModel4 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation models4 := (carrier_models4 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation read4 := (read_env4 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation keep4 := (keep_env4 pr le weak rank ident tf tl tw dim T inside X solid).

  Local Definition at4 U (e : E4 U) := e.1.1.1.
  Definition local4 p : NormalizedMap (one (T p)) (c4 (Below p)) :=
    solid_fourth_image pr le weak rank ident tf tl tw dim T inside X (Below p) (T p)
      (inside_image pr tl T inside p) (solid p).

  Definition tower_index n (U : Reg) := {p : C & {_ : rank p = n & certificate le U p}}.

  Definition E5 U : Type0 :=
    {e : E4 U & forall z : tower_index 4 U,
      r4 (include_faces pr le weak z.2.2) e =
      (local4 z.1).1 (at4 U e z.1 (z.2.2 z.1 (ident z.1)))}.
  Definition c5 U (x : X) : E5 U := (c4 U x; fun z => (local4 z.1).2 x).
  Definition r5 {U V : Reg} (j : forall p, U p -> V p) (e : E5 V) : E5 U :=
    (r4 j e.1; fun z : tower_index 4 U => e.2 (z.1;z.2.1;map_certificate le j z.2.2)).
  Definition at5 U (e : E5 U) := at4 U e.1.
  Definition local5 p : NormalizedMap (one (T p)) (c5 (Below p)) :=
    (fun s => c5 (Below p) ((boxunit p)^-1 s);
      fun x => ap (c5 (Below p)) (eissect (boxunit p) x)^).
  Local Definition domain4 p := local_domain_equiv (boxunit p) (c4 (Below p)) (local4 p).
  Local Definition boundary4 (m : M4) p (z : LocalDomain (local4 p).1) :=
    read4 m (Below p) z.2.1.
  Definition choice4 (m : M4) p :=
    normalized_cell (domain4 p) (boundary4 m p) (@const4 C pr le weak rank (Below p) X)
      (rel4 pr le weak rank (Below p) (@paths@{Set} X)) (keep4 m (Below p))
      (fun x y h => rc4 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition choices4 (m : M4) p : Contr (choice4 m p) :=
    unique_carrier_cell (domain4 p) (boundary4 m p) (@const4 C pr le weak rank (Below p) X)
      (rel4 pr le weak rank (Below p) (@paths@{Set} X))
      (functional4 pr le weak rank (@paths@{Set} X) (fun x => contr_basedpaths x) (Below p))
      (keep4 m (Below p)) (fun x y h => rc4 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition M5 : Type0 := {m : M4 & forall p, rank p = 4%nat -> choice4 m p}.
  Definition models5 : Contr M5 :=
    @istrunc_sigma _ _ _ models4 (fun m => @contr_forall _ _ _
      (fun p => @contr_forall _ _ _ (fun _ => choices4 m p))).
  Definition read5 (m : M5) U (e : E5 U) : cochain5 pr le weak rank U X :=
    (read4 m.1 U e.1; fun p h u => (m.2 p h).1
      (at4 U e.1 p (u p (ident p)); r4 (include_faces pr le weak u) e.1; e.2 (p;h;u))).
  Definition keep5 (m : M5) U (x : X) :
    rel5 pr le weak rank U (@paths@{Set} X) (const5 pr le weak rank U x) (read5 m U (c5 U x)) :=
    (keep4 m.1 U x; fun p h u => (m.2 p h).2 x).
  Definition source5 (m : M5) {U V : Reg} (j : forall p, U p -> V p) (e : E5 V) :
    res5 pr le weak rank j (read5 m V e) = read5 m U (r5 j e) := idpath.

  Definition E6 U : Type0 :=
    {e : E5 U & forall z : tower_index 5 U,
      r5 (include_faces pr le weak z.2.2) e =
      (local5 z.1).1 (at5 U e z.1 (z.2.2 z.1 (ident z.1)))}.
  Definition c6 U (x : X) : E6 U := (c5 U x; fun z => (local5 z.1).2 x).
  Definition r6 {U V : Reg} (j : forall p, U p -> V p) (e : E6 V) : E6 U :=
    (r5 j e.1; fun z : tower_index 5 U => e.2 (z.1;z.2.1;map_certificate le j z.2.2)).
  Definition at6 U (e : E6 U) := at5 U e.1.
  Definition local6 p : NormalizedMap (one (T p)) (c6 (Below p)) :=
    (fun s => c6 (Below p) ((boxunit p)^-1 s);
      fun x => ap (c6 (Below p)) (eissect (boxunit p) x)^).
  Local Definition domain5 p := local_domain_equiv (boxunit p) (c5 (Below p)) (local5 p).
  Local Definition boundary5 (m : M5) p (z : LocalDomain (local5 p).1) :=
    read5 m (Below p) z.2.1.
  Definition choice5 (m : M5) p :=
    normalized_cell (domain5 p) (boundary5 m p) (@const5 C pr le weak rank (Below p) X)
      (rel5 pr le weak rank (Below p) (@paths@{Set} X)) (keep5 m (Below p))
      (fun x y h => rc5 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition choices5 (m : M5) p : Contr (choice5 m p) :=
    unique_carrier_cell (domain5 p) (boundary5 m p) (@const5 C pr le weak rank (Below p) X)
      (rel5 pr le weak rank (Below p) (@paths@{Set} X))
      (functional5 pr le weak rank (@paths@{Set} X) (fun x => contr_basedpaths x) (Below p))
      (keep5 m (Below p)) (fun x y h => rc5 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition M6 : Type0 := {m : M5 & forall p, rank p = 5%nat -> choice5 m p}.
  Definition models6 : Contr M6 :=
    @istrunc_sigma _ _ _ models5 (fun m => @contr_forall _ _ _
      (fun p => @contr_forall _ _ _ (fun _ => choices5 m p))).
  Definition read6 (m : M6) U (e : E6 U) : cochain6 pr le weak rank U X :=
    (read5 m.1 U e.1; fun p h u => (m.2 p h).1
      (at5 U e.1 p (u p (ident p)); r5 (include_faces pr le weak u) e.1; e.2 (p;h;u))).
  Definition keep6 (m : M6) U (x : X) :
    rel6 pr le weak rank U (@paths@{Set} X) (const6 pr le weak rank U x) (read6 m U (c6 U x)) :=
    (keep5 m.1 U x; fun p h u => (m.2 p h).2 x).
  Definition source6 (m : M6) {U V : Reg} (j : forall p, U p -> V p) (e : E6 V) :
    res6 pr le weak rank j (read6 m V e) = read6 m U (r6 j e) := idpath.

  Definition E7 U : Type0 :=
    {e : E6 U & forall z : tower_index 6 U,
      r6 (include_faces pr le weak z.2.2) e =
      (local6 z.1).1 (at6 U e z.1 (z.2.2 z.1 (ident z.1)))}.
  Definition c7 U (x : X) : E7 U := (c6 U x; fun z => (local6 z.1).2 x).
  Definition r7 {U V : Reg} (j : forall p, U p -> V p) (e : E7 V) : E7 U :=
    (r6 j e.1; fun z : tower_index 6 U => e.2 (z.1;z.2.1;map_certificate le j z.2.2)).
  Definition at7 U (e : E7 U) := at6 U e.1.
  Definition local7 p : NormalizedMap (one (T p)) (c7 (Below p)) :=
    (fun s => c7 (Below p) ((boxunit p)^-1 s);
      fun x => ap (c7 (Below p)) (eissect (boxunit p) x)^).
  Local Definition domain6 p := local_domain_equiv (boxunit p) (c6 (Below p)) (local6 p).
  Local Definition boundary6 (m : M6) p (z : LocalDomain (local6 p).1) :=
    read6 m (Below p) z.2.1.
  Definition choice6 (m : M6) p :=
    normalized_cell (domain6 p) (boundary6 m p) (@const6 C pr le weak rank (Below p) X)
      (rel6 pr le weak rank (Below p) (@paths@{Set} X)) (keep6 m (Below p))
      (fun x y h => rc6 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition choices6 (m : M6) p : Contr (choice6 m p) :=
    unique_carrier_cell (domain6 p) (boundary6 m p) (@const6 C pr le weak rank (Below p) X)
      (rel6 pr le weak rank (Below p) (@paths@{Set} X))
      (functional6 pr le weak rank (@paths@{Set} X) (fun x => contr_basedpaths x) (Below p))
      (keep6 m (Below p)) (fun x y h => rc6 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition M7 : Type0 := {m : M6 & forall p, rank p = 6%nat -> choice6 m p}.
  Definition models7 : Contr M7 :=
    @istrunc_sigma _ _ _ models6 (fun m => @contr_forall _ _ _
      (fun p => @contr_forall _ _ _ (fun _ => choices6 m p))).
  Definition read7 (m : M7) U (e : E7 U) : cochain7 pr le weak rank U X :=
    (read6 m.1 U e.1; fun p h u => (m.2 p h).1
      (at6 U e.1 p (u p (ident p)); r6 (include_faces pr le weak u) e.1; e.2 (p;h;u))).
  Definition keep7 (m : M7) U (x : X) :
    rel7 pr le weak rank U (@paths@{Set} X) (const7 pr le weak rank U x) (read7 m U (c7 U x)) :=
    (keep6 m.1 U x; fun p h u => (m.2 p h).2 x).
  Definition source7 (m : M7) {U V : Reg} (j : forall p, U p -> V p) (e : E7 V) :
    res7 pr le weak rank j (read7 m V e) = read7 m U (r7 j e) := idpath.

  Definition E8 U : Type0 :=
    {e : E7 U & forall z : tower_index 7 U,
      r7 (include_faces pr le weak z.2.2) e =
      (local7 z.1).1 (at7 U e z.1 (z.2.2 z.1 (ident z.1)))}.
  Definition c8 U (x : X) : E8 U := (c7 U x; fun z => (local7 z.1).2 x).
  Definition r8 {U V : Reg} (j : forall p, U p -> V p) (e : E8 V) : E8 U :=
    (r7 j e.1; fun z : tower_index 7 U => e.2 (z.1;z.2.1;map_certificate le j z.2.2)).
  Definition at8 U (e : E8 U) := at7 U e.1.
  Definition local8 p : NormalizedMap (one (T p)) (c8 (Below p)) :=
    (fun s => c8 (Below p) ((boxunit p)^-1 s);
      fun x => ap (c8 (Below p)) (eissect (boxunit p) x)^).
  Local Definition domain7 p := local_domain_equiv (boxunit p) (c7 (Below p)) (local7 p).
  Local Definition boundary7 (m : M7) p (z : LocalDomain (local7 p).1) :=
    read7 m (Below p) z.2.1.
  Definition choice7 (m : M7) p :=
    normalized_cell (domain7 p) (boundary7 m p) (@const7 C pr le weak rank (Below p) X)
      (rel7 pr le weak rank (Below p) (@paths@{Set} X)) (keep7 m (Below p))
      (fun x y h => rc7 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition choices7 (m : M7) p : Contr (choice7 m p) :=
    unique_carrier_cell (domain7 p) (boundary7 m p) (@const7 C pr le weak rank (Below p) X)
      (rel7 pr le weak rank (Below p) (@paths@{Set} X))
      (functional7 pr le weak rank (@paths@{Set} X) (fun x => contr_basedpaths x) (Below p))
      (keep7 m (Below p)) (fun x y h => rc7 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition M8 : Type0 := {m : M7 & forall p, rank p = 7%nat -> choice7 m p}.
  Definition models8 : Contr M8 :=
    @istrunc_sigma _ _ _ models7 (fun m => @contr_forall _ _ _
      (fun p => @contr_forall _ _ _ (fun _ => choices7 m p))).
  Definition read8 (m : M8) U (e : E8 U) : cochain8 pr le weak rank U X :=
    (read7 m.1 U e.1; fun p h u => (m.2 p h).1
      (at7 U e.1 p (u p (ident p)); r7 (include_faces pr le weak u) e.1; e.2 (p;h;u))).
  Definition keep8 (m : M8) U (x : X) :
    rel8 pr le weak rank U (@paths@{Set} X) (const8 pr le weak rank U x) (read8 m U (c8 U x)) :=
    (keep7 m.1 U x; fun p h u => (m.2 p h).2 x).
  Definition source8 (m : M8) {U V : Reg} (j : forall p, U p -> V p) (e : E8 V) :
    res8 pr le weak rank j (read8 m V e) = read8 m U (r8 j e) := idpath.

  Definition E9 U : Type0 :=
    {e : E8 U & forall z : tower_index 8 U,
      r8 (include_faces pr le weak z.2.2) e =
      (local8 z.1).1 (at8 U e z.1 (z.2.2 z.1 (ident z.1)))}.
  Definition c9 U (x : X) : E9 U := (c8 U x; fun z => (local8 z.1).2 x).
  Definition r9 {U V : Reg} (j : forall p, U p -> V p) (e : E9 V) : E9 U :=
    (r8 j e.1; fun z : tower_index 8 U => e.2 (z.1;z.2.1;map_certificate le j z.2.2)).
  Definition at9 U (e : E9 U) := at8 U e.1.
  Definition local9 p : NormalizedMap (one (T p)) (c9 (Below p)) :=
    (fun s => c9 (Below p) ((boxunit p)^-1 s);
      fun x => ap (c9 (Below p)) (eissect (boxunit p) x)^).
  Local Definition domain8 p := local_domain_equiv (boxunit p) (c8 (Below p)) (local8 p).
  Local Definition boundary8 (m : M8) p (z : LocalDomain (local8 p).1) :=
    read8 m (Below p) z.2.1.
  Definition choice8 (m : M8) p :=
    normalized_cell (domain8 p) (boundary8 m p) (@const8 C pr le weak rank (Below p) X)
      (rel8 pr le weak rank (Below p) (@paths@{Set} X)) (keep8 m (Below p))
      (fun x y h => rc8 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition choices8 (m : M8) p : Contr (choice8 m p) :=
    unique_carrier_cell (domain8 p) (boundary8 m p) (@const8 C pr le weak rank (Below p) X)
      (rel8 pr le weak rank (Below p) (@paths@{Set} X))
      (functional8 pr le weak rank (@paths@{Set} X) (fun x => contr_basedpaths x) (Below p))
      (keep8 m (Below p)) (fun x y h => rc8 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition M9 : Type0 := {m : M8 & forall p, rank p = 8%nat -> choice8 m p}.
  Definition models9 : Contr M9 :=
    @istrunc_sigma _ _ _ models8 (fun m => @contr_forall _ _ _
      (fun p => @contr_forall _ _ _ (fun _ => choices8 m p))).
  Definition read9 (m : M9) U (e : E9 U) : cochain9 pr le weak rank U X :=
    (read8 m.1 U e.1; fun p h u => (m.2 p h).1
      (at8 U e.1 p (u p (ident p)); r8 (include_faces pr le weak u) e.1; e.2 (p;h;u))).
  Definition keep9 (m : M9) U (x : X) :
    rel9 pr le weak rank U (@paths@{Set} X) (const9 pr le weak rank U x) (read9 m U (c9 U x)) :=
    (keep8 m.1 U x; fun p h u => (m.2 p h).2 x).
  Definition source9 (m : M9) {U V : Reg} (j : forall p, U p -> V p) (e : E9 V) :
    res9 pr le weak rank j (read9 m V e) = read9 m U (r9 j e) := idpath.

  Definition E10 U : Type0 :=
    {e : E9 U & forall z : tower_index 9 U,
      r9 (include_faces pr le weak z.2.2) e =
      (local9 z.1).1 (at9 U e z.1 (z.2.2 z.1 (ident z.1)))}.
  Definition c10 U (x : X) : E10 U := (c9 U x; fun z => (local9 z.1).2 x).
  Definition r10 {U V : Reg} (j : forall p, U p -> V p) (e : E10 V) : E10 U :=
    (r9 j e.1; fun z : tower_index 9 U => e.2 (z.1;z.2.1;map_certificate le j z.2.2)).
  Definition at10 U (e : E10 U) := at9 U e.1.
  Definition local10 p : NormalizedMap (one (T p)) (c10 (Below p)) :=
    (fun s => c10 (Below p) ((boxunit p)^-1 s);
      fun x => ap (c10 (Below p)) (eissect (boxunit p) x)^).
  Local Definition domain9 p := local_domain_equiv (boxunit p) (c9 (Below p)) (local9 p).
  Local Definition boundary9 (m : M9) p (z : LocalDomain (local9 p).1) :=
    read9 m (Below p) z.2.1.
  Definition choice9 (m : M9) p :=
    normalized_cell (domain9 p) (boundary9 m p) (@const9 C pr le weak rank (Below p) X)
      (rel9 pr le weak rank (Below p) (@paths@{Set} X)) (keep9 m (Below p))
      (fun x y h => rc9 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition choices9 (m : M9) p : Contr (choice9 m p) :=
    unique_carrier_cell (domain9 p) (boundary9 m p) (@const9 C pr le weak rank (Below p) X)
      (rel9 pr le weak rank (Below p) (@paths@{Set} X))
      (functional9 pr le weak rank (@paths@{Set} X) (fun x => contr_basedpaths x) (Below p))
      (keep9 m (Below p)) (fun x y h => rc9 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition M10 : Type0 := {m : M9 & forall p, rank p = 9%nat -> choice9 m p}.
  Definition models10 : Contr M10 :=
    @istrunc_sigma _ _ _ models9 (fun m => @contr_forall _ _ _
      (fun p => @contr_forall _ _ _ (fun _ => choices9 m p))).
  Definition read10 (m : M10) U (e : E10 U) : cochain10 pr le weak rank U X :=
    (read9 m.1 U e.1; fun p h u => (m.2 p h).1
      (at9 U e.1 p (u p (ident p)); r9 (include_faces pr le weak u) e.1; e.2 (p;h;u))).
  Definition keep10 (m : M10) U (x : X) :
    rel10 pr le weak rank U (@paths@{Set} X) (const10 pr le weak rank U x) (read10 m U (c10 U x)) :=
    (keep9 m.1 U x; fun p h u => (m.2 p h).2 x).
  Definition source10 (m : M10) {U V : Reg} (j : forall p, U p -> V p) (e : E10 V) :
    res10 pr le weak rank j (read10 m V e) = read10 m U (r10 j e) := idpath.

  Definition E11 U : Type0 :=
    {e : E10 U & forall z : tower_index 10 U,
      r10 (include_faces pr le weak z.2.2) e =
      (local10 z.1).1 (at10 U e z.1 (z.2.2 z.1 (ident z.1)))}.
  Definition c11 U (x : X) : E11 U := (c10 U x; fun z => (local10 z.1).2 x).
  Definition r11 {U V : Reg} (j : forall p, U p -> V p) (e : E11 V) : E11 U :=
    (r10 j e.1; fun z : tower_index 10 U => e.2 (z.1;z.2.1;map_certificate le j z.2.2)).
  Definition at11 U (e : E11 U) := at10 U e.1.
  Definition local11 p : NormalizedMap (one (T p)) (c11 (Below p)) :=
    (fun s => c11 (Below p) ((boxunit p)^-1 s);
      fun x => ap (c11 (Below p)) (eissect (boxunit p) x)^).
  Local Definition domain10 p := local_domain_equiv (boxunit p) (c10 (Below p)) (local10 p).
  Local Definition boundary10 (m : M10) p (z : LocalDomain (local10 p).1) :=
    read10 m (Below p) z.2.1.
  Definition choice10 (m : M10) p :=
    normalized_cell (domain10 p) (boundary10 m p) (@const10 C pr le weak rank (Below p) X)
      (rel10 pr le weak rank (Below p) (@paths@{Set} X)) (keep10 m (Below p))
      (fun x y h => rc10 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition choices10 (m : M10) p : Contr (choice10 m p) :=
    unique_carrier_cell (domain10 p) (boundary10 m p) (@const10 C pr le weak rank (Below p) X)
      (rel10 pr le weak rank (Below p) (@paths@{Set} X))
      (functional10 pr le weak rank (@paths@{Set} X) (fun x => contr_basedpaths x) (Below p))
      (keep10 m (Below p)) (fun x y h => rc10 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition M11 : Type0 := {m : M10 & forall p, rank p = 10%nat -> choice10 m p}.
  Definition models11 : Contr M11 :=
    @istrunc_sigma _ _ _ models10 (fun m => @contr_forall _ _ _
      (fun p => @contr_forall _ _ _ (fun _ => choices10 m p))).
  Definition read11 (m : M11) U (e : E11 U) : cochain11 pr le weak rank U X :=
    (read10 m.1 U e.1; fun p h u => (m.2 p h).1
      (at10 U e.1 p (u p (ident p)); r10 (include_faces pr le weak u) e.1; e.2 (p;h;u))).
  Definition keep11 (m : M11) U (x : X) :
    rel11 pr le weak rank U (@paths@{Set} X) (const11 pr le weak rank U x) (read11 m U (c11 U x)) :=
    (keep10 m.1 U x; fun p h u => (m.2 p h).2 x).
  Definition source11 (m : M11) {U V : Reg} (j : forall p, U p -> V p) (e : E11 V) :
    res11 pr le weak rank j (read11 m V e) = read11 m U (r11 j e) := idpath.

  Definition E12 U : Type0 :=
    {e : E11 U & forall z : tower_index 11 U,
      r11 (include_faces pr le weak z.2.2) e =
      (local11 z.1).1 (at11 U e z.1 (z.2.2 z.1 (ident z.1)))}.
  Definition c12 U (x : X) : E12 U := (c11 U x; fun z => (local11 z.1).2 x).
  Definition r12 {U V : Reg} (j : forall p, U p -> V p) (e : E12 V) : E12 U :=
    (r11 j e.1; fun z : tower_index 11 U => e.2 (z.1;z.2.1;map_certificate le j z.2.2)).
  Definition at12 U (e : E12 U) := at11 U e.1.
  Definition local12 p : NormalizedMap (one (T p)) (c12 (Below p)) :=
    (fun s => c12 (Below p) ((boxunit p)^-1 s);
      fun x => ap (c12 (Below p)) (eissect (boxunit p) x)^).
  Local Definition domain11 p := local_domain_equiv (boxunit p) (c11 (Below p)) (local11 p).
  Local Definition boundary11 (m : M11) p (z : LocalDomain (local11 p).1) :=
    read11 m (Below p) z.2.1.
  Definition choice11 (m : M11) p :=
    normalized_cell (domain11 p) (boundary11 m p) (@const11 C pr le weak rank (Below p) X)
      (rel11 pr le weak rank (Below p) (@paths@{Set} X)) (keep11 m (Below p))
      (fun x y h => rc11 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition choices11 (m : M11) p : Contr (choice11 m p) :=
    unique_carrier_cell (domain11 p) (boundary11 m p) (@const11 C pr le weak rank (Below p) X)
      (rel11 pr le weak rank (Below p) (@paths@{Set} X))
      (functional11 pr le weak rank (@paths@{Set} X) (fun x => contr_basedpaths x) (Below p))
      (keep11 m (Below p)) (fun x y h => rc11 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition M12 : Type0 := {m : M11 & forall p, rank p = 11%nat -> choice11 m p}.
  Definition models12 : Contr M12 :=
    @istrunc_sigma _ _ _ models11 (fun m => @contr_forall _ _ _
      (fun p => @contr_forall _ _ _ (fun _ => choices11 m p))).
  Definition read12 (m : M12) U (e : E12 U) : cochain12 pr le weak rank U X :=
    (read11 m.1 U e.1; fun p h u => (m.2 p h).1
      (at11 U e.1 p (u p (ident p)); r11 (include_faces pr le weak u) e.1; e.2 (p;h;u))).
  Definition keep12 (m : M12) U (x : X) :
    rel12 pr le weak rank U (@paths@{Set} X) (const12 pr le weak rank U x) (read12 m U (c12 U x)) :=
    (keep11 m.1 U x; fun p h u => (m.2 p h).2 x).
  Definition source12 (m : M12) {U V : Reg} (j : forall p, U p -> V p) (e : E12 V) :
    res12 pr le weak rank j (read12 m V e) = read12 m U (r12 j e) := idpath.

  Definition E13 U : Type0 :=
    {e : E12 U & forall z : tower_index 12 U,
      r12 (include_faces pr le weak z.2.2) e =
      (local12 z.1).1 (at12 U e z.1 (z.2.2 z.1 (ident z.1)))}.
  Definition c13 U (x : X) : E13 U := (c12 U x; fun z => (local12 z.1).2 x).
  Definition r13 {U V : Reg} (j : forall p, U p -> V p) (e : E13 V) : E13 U :=
    (r12 j e.1; fun z : tower_index 12 U => e.2 (z.1;z.2.1;map_certificate le j z.2.2)).
  Definition at13 U (e : E13 U) := at12 U e.1.
  Definition local13 p : NormalizedMap (one (T p)) (c13 (Below p)) :=
    (fun s => c13 (Below p) ((boxunit p)^-1 s);
      fun x => ap (c13 (Below p)) (eissect (boxunit p) x)^).
  Local Definition domain12 p := local_domain_equiv (boxunit p) (c12 (Below p)) (local12 p).
  Local Definition boundary12 (m : M12) p (z : LocalDomain (local12 p).1) :=
    read12 m (Below p) z.2.1.
  Definition choice12 (m : M12) p :=
    normalized_cell (domain12 p) (boundary12 m p) (@const12 C pr le weak rank (Below p) X)
      (rel12 pr le weak rank (Below p) (@paths@{Set} X)) (keep12 m (Below p))
      (fun x y h => rc12 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition choices12 (m : M12) p : Contr (choice12 m p) :=
    unique_carrier_cell (domain12 p) (boundary12 m p) (@const12 C pr le weak rank (Below p) X)
      (rel12 pr le weak rank (Below p) (@paths@{Set} X))
      (functional12 pr le weak rank (@paths@{Set} X) (fun x => contr_basedpaths x) (Below p))
      (keep12 m (Below p)) (fun x y h => rc12 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition M13 : Type0 := {m : M12 & forall p, rank p = 12%nat -> choice12 m p}.
  Definition models13 : Contr M13 :=
    @istrunc_sigma _ _ _ models12 (fun m => @contr_forall _ _ _
      (fun p => @contr_forall _ _ _ (fun _ => choices12 m p))).
  Definition read13 (m : M13) U (e : E13 U) : cochain13 pr le weak rank U X :=
    (read12 m.1 U e.1; fun p h u => (m.2 p h).1
      (at12 U e.1 p (u p (ident p)); r12 (include_faces pr le weak u) e.1; e.2 (p;h;u))).
  Definition keep13 (m : M13) U (x : X) :
    rel13 pr le weak rank U (@paths@{Set} X) (const13 pr le weak rank U x) (read13 m U (c13 U x)) :=
    (keep12 m.1 U x; fun p h u => (m.2 p h).2 x).
  Definition source13 (m : M13) {U V : Reg} (j : forall p, U p -> V p) (e : E13 V) :
    res13 pr le weak rank j (read13 m V e) = read13 m U (r13 j e) := idpath.

  Definition E14 U : Type0 :=
    {e : E13 U & forall z : tower_index 13 U,
      r13 (include_faces pr le weak z.2.2) e =
      (local13 z.1).1 (at13 U e z.1 (z.2.2 z.1 (ident z.1)))}.
  Definition c14 U (x : X) : E14 U := (c13 U x; fun z => (local13 z.1).2 x).
  Definition r14 {U V : Reg} (j : forall p, U p -> V p) (e : E14 V) : E14 U :=
    (r13 j e.1; fun z : tower_index 13 U => e.2 (z.1;z.2.1;map_certificate le j z.2.2)).
  Definition at14 U (e : E14 U) := at13 U e.1.
  Definition local14 p : NormalizedMap (one (T p)) (c14 (Below p)) :=
    (fun s => c14 (Below p) ((boxunit p)^-1 s);
      fun x => ap (c14 (Below p)) (eissect (boxunit p) x)^).
  Local Definition domain13 p := local_domain_equiv (boxunit p) (c13 (Below p)) (local13 p).
  Local Definition boundary13 (m : M13) p (z : LocalDomain (local13 p).1) :=
    read13 m (Below p) z.2.1.
  Definition choice13 (m : M13) p :=
    normalized_cell (domain13 p) (boundary13 m p) (@const13 C pr le weak rank (Below p) X)
      (rel13 pr le weak rank (Below p) (@paths@{Set} X)) (keep13 m (Below p))
      (fun x y h => rc13 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition choices13 (m : M13) p : Contr (choice13 m p) :=
    unique_carrier_cell (domain13 p) (boundary13 m p) (@const13 C pr le weak rank (Below p) X)
      (rel13 pr le weak rank (Below p) (@paths@{Set} X))
      (functional13 pr le weak rank (@paths@{Set} X) (fun x => contr_basedpaths x) (Below p))
      (keep13 m (Below p)) (fun x y h => rc13 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition M14 : Type0 := {m : M13 & forall p, rank p = 13%nat -> choice13 m p}.
  Definition models14 : Contr M14 :=
    @istrunc_sigma _ _ _ models13 (fun m => @contr_forall _ _ _
      (fun p => @contr_forall _ _ _ (fun _ => choices13 m p))).
  Definition read14 (m : M14) U (e : E14 U) : cochain14 pr le weak rank U X :=
    (read13 m.1 U e.1; fun p h u => (m.2 p h).1
      (at13 U e.1 p (u p (ident p)); r13 (include_faces pr le weak u) e.1; e.2 (p;h;u))).
  Definition keep14 (m : M14) U (x : X) :
    rel14 pr le weak rank U (@paths@{Set} X) (const14 pr le weak rank U x) (read14 m U (c14 U x)) :=
    (keep13 m.1 U x; fun p h u => (m.2 p h).2 x).
  Definition source14 (m : M14) {U V : Reg} (j : forall p, U p -> V p) (e : E14 V) :
    res14 pr le weak rank j (read14 m V e) = read14 m U (r14 j e) := idpath.

  Definition E15 U : Type0 :=
    {e : E14 U & forall z : tower_index 14 U,
      r14 (include_faces pr le weak z.2.2) e =
      (local14 z.1).1 (at14 U e z.1 (z.2.2 z.1 (ident z.1)))}.
  Definition c15 U (x : X) : E15 U := (c14 U x; fun z => (local14 z.1).2 x).
  Definition r15 {U V : Reg} (j : forall p, U p -> V p) (e : E15 V) : E15 U :=
    (r14 j e.1; fun z : tower_index 14 U => e.2 (z.1;z.2.1;map_certificate le j z.2.2)).
  Definition at15 U (e : E15 U) := at14 U e.1.
  Definition local15 p : NormalizedMap (one (T p)) (c15 (Below p)) :=
    (fun s => c15 (Below p) ((boxunit p)^-1 s);
      fun x => ap (c15 (Below p)) (eissect (boxunit p) x)^).
  Local Definition domain14 p := local_domain_equiv (boxunit p) (c14 (Below p)) (local14 p).
  Local Definition boundary14 (m : M14) p (z : LocalDomain (local14 p).1) :=
    read14 m (Below p) z.2.1.
  Definition choice14 (m : M14) p :=
    normalized_cell (domain14 p) (boundary14 m p) (@const14 C pr le weak rank (Below p) X)
      (rel14 pr le weak rank (Below p) (@paths@{Set} X)) (keep14 m (Below p))
      (fun x y h => rc14 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition choices14 (m : M14) p : Contr (choice14 m p) :=
    unique_carrier_cell (domain14 p) (boundary14 m p) (@const14 C pr le weak rank (Below p) X)
      (rel14 pr le weak rank (Below p) (@paths@{Set} X))
      (functional14 pr le weak rank (@paths@{Set} X) (fun x => contr_basedpaths x) (Below p))
      (keep14 m (Below p)) (fun x y h => rc14 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition M15 : Type0 := {m : M14 & forall p, rank p = 14%nat -> choice14 m p}.
  Definition models15 : Contr M15 :=
    @istrunc_sigma _ _ _ models14 (fun m => @contr_forall _ _ _
      (fun p => @contr_forall _ _ _ (fun _ => choices14 m p))).
  Definition read15 (m : M15) U (e : E15 U) : cochain15 pr le weak rank U X :=
    (read14 m.1 U e.1; fun p h u => (m.2 p h).1
      (at14 U e.1 p (u p (ident p)); r14 (include_faces pr le weak u) e.1; e.2 (p;h;u))).
  Definition keep15 (m : M15) U (x : X) :
    rel15 pr le weak rank U (@paths@{Set} X) (const15 pr le weak rank U x) (read15 m U (c15 U x)) :=
    (keep14 m.1 U x; fun p h u => (m.2 p h).2 x).
  Definition source15 (m : M15) {U V : Reg} (j : forall p, U p -> V p) (e : E15 V) :
    res15 pr le weak rank j (read15 m V e) = read15 m U (r15 j e) := idpath.

  Definition supplied_reader15 U : NormalizedMap (c15 U) (@const15 C pr le weak rank U X) :=
    (read15 (@center _ models15) U; fun x =>
      decode_relation (rel15 pr le weak rank U (@paths@{Set} X))
        (functional15 pr le weak rank (@paths@{Set} X) (fun y => contr_basedpaths y) U)
        (rc15 pr le weak rank U (@paths@{Set} X) (idpath x))
        (keep15 (@center _ models15) U x)).
End Tower.

