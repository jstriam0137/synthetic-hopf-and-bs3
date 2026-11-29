(** Pointed charts, complete normalized H-space records and their unit paths.
    The type of all varying pointed models of a fixed pointed fibre is
    contractible by pointed univalence. Nothing truncates the H-space records. *)
From HoTT Require Import Basics Types Pointed Homotopy.HSpace.Core.
Unset Allow StrictProp.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Definition FiberChart (F : pType) := {Y : pType & Y <~>* F}.
Definition HSpaceModel := {Y : pType & IsHSpace Y}.

Section Charts.
  Context `{Univalence} (F : pType).
  Local Instance chart_contractible : Contr (FiberChart F).
  Proof.
    refine (contr_equiv' {Y : pType & Y = F} _).
    apply equiv_functor_sigma_id. intro Y. exact (equiv_path_ptype Y F)^-1%equiv.
  Defined.

  Definition chart_path (c d : FiberChart F) : c = d := path_ishprop c d.
  Definition chart_triangle (c d e : FiberChart F) :
    chart_path c d @ chart_path d e = chart_path c e := path_ishprop _ _.

  Definition chart_reindex {Y : pType} (d : FiberChart F) (a : Y <~>* d.1)
    : FiberChart F := (Y; d.2 o*E a).

  Local Definition chart_transport_id {Y Z : pType} (p : Y = Z) (e : Z <~>* F)
    : transport (fun T => T <~>* F) p (e o*E pequiv_path p) = e.
  Proof. destruct p. apply path_pequiv. exact (pmap_precompose_idmap e). Defined.

  Definition chart_path_over {Y : pType} (d : FiberChart F) (a : Y <~>* d.1)
    : ap pr1 (chart_path (chart_reindex d a) d) = path_ptype a.
  Proof.
    destruct d as [Z e]. simpl in a.
    pose (p := path_ptype a).
    assert (b : pequiv_path p = a) by exact (eissect (equiv_path_ptype Y Z) a).
    assert (q : transport (fun T => T <~>* F) p (e o*E a) = e).
    { rewrite <- b. exact (chart_transport_id p e). }
    pose (s := path_sigma' (fun T => T <~>* F) p q).
    refine (ap (ap pr1) (path_ishprop _ s) @ _).
    apply pr1_path_sigma.
  Defined.

  Context (assign : forall c : FiberChart F, IsHSpace c.1).
  Definition chart_model (c : FiberChart F) : HSpaceModel := (c.1; assign c).
  Definition compare_models (c d : FiberChart F) : chart_model c = chart_model d :=
    ap chart_model (chart_path c d).
  Definition compare_models_compose (c d e : FiberChart F) :
    compare_models c d @ compare_models d e = compare_models c e :=
    (ap_pp chart_model _ _)^ @ ap (ap chart_model) (chart_triangle c d e).
  Definition compare_models_over {Y : pType} (d : FiberChart F) (a : Y <~>* d.1) :
    pequiv_path (ap pr1 (compare_models (chart_reindex d a) d)) = a.
  Proof.
    refine (_ @ eissect (equiv_path_ptype Y d.1) a).
    apply (ap pequiv_path).
    refine ((ap_compose chart_model pr1 (chart_path (chart_reindex d a) d))^ @ _).
    exact (chart_path_over d a).
  Defined.
End Charts.

Definition model_map {U V : HSpaceModel} (p : U = V) : U.1 <~>* V.1 :=
  pequiv_path (ap pr1 p).

Definition adjusted_comparison {X Y : pType} {u u' : IsHSpace X} {v v' : IsHSpace Y}
  (l : u = u') (r : v = v') (p : (X;u) = (Y;v) :> HSpaceModel) :
  (X;u') = (Y;v') :> HSpaceModel :=
  (ap (fun h : IsHSpace X => (X;h) : HSpaceModel) l)^ @ p
  @ ap (fun h : IsHSpace Y => (Y;h) : HSpaceModel) r.
Definition adjusted_map {X Y : pType} {u u' : IsHSpace X} {v v' : IsHSpace Y}
  (l : u = u') (r : v = v') (p : (X;u) = (Y;v) :> HSpaceModel) :
  model_map (adjusted_comparison l r p) = model_map p.
Proof. destruct l,r. unfold adjusted_comparison. simpl. rewrite concat_1p,concat_p1. reflexivity. Defined.
Definition adjusted_compose {X Y Z : pType} {u u' : IsHSpace X} {v v' : IsHSpace Y}
  {w w' : IsHSpace Z} (l : u = u') (m : v = v') (r : w = w')
  (p : (X;u) = (Y;v) :> HSpaceModel) (q : (Y;v) = (Z;w) :> HSpaceModel) :
  adjusted_comparison l m p @ adjusted_comparison m r q = adjusted_comparison l r (p @ q).
Proof. destruct l,m,r. unfold adjusted_comparison. simpl. repeat rewrite concat_1p,concat_p1. reflexivity. Defined.

Definition model_product {U V : HSpaceModel} (p : U = V) (x y : U.1) :
  model_map p (@hspace_op _ U.2 x y) = @hspace_op _ V.2 (model_map p x) (model_map p y).
Proof. destruct p. reflexivity. Defined.
Definition model_left_unit {U V : HSpaceModel} (p : U = V) (x : U.1) :
  model_product p (point U.1) x
  @ ap (fun z => @hspace_op _ V.2 z (model_map p x)) (point_eq (model_map p))
  @ @hspace_left_identity _ V.2 (model_map p x) = ap (model_map p) (@hspace_left_identity _ U.2 x).
Proof. destruct p. simpl. rewrite ap_idmap. apply concat_1p. Defined.
Definition model_right_unit {U V : HSpaceModel} (p : U = V) (x : U.1) :
  model_product p x (point U.1)
  @ ap (@hspace_op _ V.2 (model_map p x)) (point_eq (model_map p))
  @ @hspace_right_identity _ V.2 (model_map p x) = ap (model_map p) (@hspace_right_identity _ U.2 x).
Proof. destruct p. simpl. rewrite ap_idmap. apply concat_1p. Defined.

(** I indexes the meridians.  Its type is fixed when the coordinates Y of a
    fibre change.  The second input and the output both use the chart Y. *)
Definition orbit_hspace (I Y : pType) (m : I -> Y -> Y)
  (el : IsEquiv (m (point I))) (er : IsEquiv (fun i => m i (point Y))) : IsHSpace Y.
Proof.
  pose (L := Build_Equiv _ _ (m (point I)) el).
  pose (R := Build_Equiv _ _ (fun i => m i (point Y)) er).
  snapply Build_IsHSpace.
  - exact (fun x y => L^-1 (m (R^-1 (L x)) y)).
  - intro y. exact (ap (fun t => L^-1 (m t y)) (eissect R (point I)) @ eissect L y).
  - intro x. exact (ap L^-1 (eisretr R (L x)) @ eissect L x).
Defined.

Section Orbit.
  Context (I F : pType) (act : I -> F <~> F)
    (orbit : IsEquiv (fun i => act i (point F))).
  Definition raw_orbit (c : FiberChart F) (i : I) (y : c.1) : c.1 :=
    c.2^-1 (act i (c.2 y)).
  Definition left_orbit (c : FiberChart F) : IsEquiv (raw_orbit c (point I)).
  Proof. exact (equiv_isequiv ((pointed_equiv_equiv c.2)^-1 oE act (point I) oE pointed_equiv_equiv c.2)). Defined.
  Definition right_orbit (c : FiberChart F) : IsEquiv (fun i => raw_orbit c i (point c.1)).
  Proof.
    refine (isequiv_homotopic ((pointed_equiv_equiv c.2)^-1 oE
      Build_Equiv _ _ (fun i => act i (point F)) orbit) _).
    intro i. exact (ap (fun f => c.2^-1 (act i f)) (point_eq c.2)^).
  Defined.
  Definition chart_recovered (c : FiberChart F) : IsHSpace c.1 :=
    orbit_hspace I c.1 (raw_orbit c) (left_orbit c) (right_orbit c).
End Orbit.
