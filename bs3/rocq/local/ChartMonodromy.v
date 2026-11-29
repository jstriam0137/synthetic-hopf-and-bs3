From HoTT Require Import Basics Types Truncations HSet.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces.BAut Require Import Bool.
From HoTT.Spaces.Finite Require Import Finite.
From HoTT.Homotopy Require Import Join.
Require Import SignedFlags SignedAntipode AxisCharts DiagonalCharts.
Local Open Scope path_scope.

(** The sign change acts on both sides of a polar decomposition.
    We calculate it by transporting the entire decomposition, so the
    resulting homotopy includes the two-dimensional flag cells. *)
Definition join_transport_map {D : Type} (V S E : D -> Type)
  (f : forall x, V x -> Join (S x) (E x)) {x y : D} (q : x=y) (v : V x) :
  f y (transport V q v) = functor_join (transport S q) (transport E q) (f x v).
Proof. destruct q. symmetry. apply functor_join_idmap. Defined.

Definition two_signs `{Univalence} (L : Type) (h : merely (L <~> Bool)) : BAut Bool :=
  (L; Trunc_functor (-1) path_universe_uncurried h).
Definition switch_path `{Univalence} (Z : BAut Bool) := path_baut Z Z (negb_baut_bool Z).
Definition signs_swap `{Univalence} (Z : BAut Bool) : Z -> Z := negb_baut_bool Z.

Definition switch_path_square `{Univalence} (Z : BAut Bool) :
  switch_path Z @ switch_path Z = 1.
Proof.
  apply (equiv_inj (equiv_path_sigma_hprop Z Z)^-1%equiv).
  change (ap pr1 (switch_path Z @ switch_path Z) = 1).
  rewrite ap_pp. unfold switch_path. change
    (ap (BAut_pr1 Bool) (path_baut Z Z (negb_baut_bool Z))
    @ ap (BAut_pr1 Bool) (path_baut Z Z (negb_baut_bool Z)) = 1).
  rewrite !ap_pr1_path_baut, <- path_universe_compose_uncurried.
  refine (_ @ path_universe_1). apply (ap path_universe_uncurried), path_equiv, path_forall.
  baut_reduce. rewrite negb_baut_bool_bool_negb. intros []; reflexivity.
Defined.
Definition transport_involution {D : Type} (P : D -> Type) {d : D} (q : d=d)
  (square : q@q=1) (v : P d) : transport P q (transport P q v) = v.
Proof. refine ((transport_pp P q q v)^ @ _). rewrite square. reflexivity. Defined.
Local Definition same_switch `{Univalence} (Z : BAut Bool) (h : merely (Z <~> Bool)) :
  negb_baut_bool Z = negb_baut_bool (two_signs Z h) :> (Z <~> Z).
Proof.
  destruct Z as [A w]. exact (ap (fun p => (negb_baut_bool (A;p) : A <~> A)) (path_ishprop _ _)).
Defined.

Section NaturalProjection.
Context `{Univalence} {D I : Type} (U : D -> I -> BAut Bool) (S : D -> BAut Bool)
  (E : D -> Type).
Local Definition labels (d : D) (i : I) : Type := U d i.
Context (f : forall d, signed_axis_sphere I (labels d) -> Join (S d) (E d))
  (d : D) (q : d=d) (qU : forall i, ap (fun x => U x i) q = switch_path (U d i))
  (qS : ap S q = switch_path (S d)) (h : forall i, merely (labels d i <~> Bool)).

Local Definition reversal : ap labels q = sign_reversal_path I (labels d) h.
Proof.
  apply (equiv_inj (equiv_apD10 (fun _ : I => Type) _ _)), path_forall. intro i.
  change (apD10 (ap labels q) i = apD10 (sign_reversal_path I (labels d) h) i).
  unfold sign_reversal_path. rewrite apD10_path_forall.
  refine ((ap_compose labels (fun t => t i) q)^ @ _).
  refine (ap_compose (fun x => U x i) (BAut_pr1 Bool) q @ _).
  rewrite qU. refine (ap_pr1_path_baut _ @ _).
  exact (ap path_universe_uncurried (same_switch (U d i) (h i))).
Defined.

Definition polar_projection_commutes (v : signed_axis_sphere I (labels d)) :
  f d (signed_axis_antipode I (labels d) h v) =
    functor_join (signs_swap (S d)) (transport E q) (f d v).
Proof.
  refine (ap (f d) _ @ join_transport_map (fun z=>signed_axis_sphere I (labels z))
    (fun z=> S z) E f q v @ _).
  - unfold signed_axis_antipode. refine (_ @ (transport_compose (signed_axis_sphere I) labels q v)^).
    exact (ap (fun p=>transport (signed_axis_sphere I) p v) reversal^).
  - apply functor2_join; [|reflexivity]. intro s.
    refine (transport_compose (BAut_pr1 Bool) S q s @ _).
    rewrite qS. exact (transport_path_baut _ s).
Defined.
End NaturalProjection.

Section Coordinate.
Context `{Univalence} {I : Type} `{IsHSet I, DecidablePaths I} (i : I).
Local Definition label_family (Z : I -> BAut Bool) (j : I) : Type := Z j.
Local Definition equator_family (Z : I -> BAut Bool) := axis_equator (label_family Z) i.
Local Definition coordinate_loop (Z : I -> BAut Bool) : Z=Z :=
  path_forall Z Z (fun j => switch_path (Z j)).
Context (L : I -> Type) (h : forall j, merely (L j <~> Bool)).
Local Definition Z (j : I) := two_signs (L j) (h j).
Definition coordinate_equator_flip : axis_equator L i <~> axis_equator L i :=
  equiv_transport equator_family (coordinate_loop Z).
Definition coordinate_equator_flip_twice : coordinate_equator_flip o coordinate_equator_flip == idmap.
Proof.
  intro x. refine (transport_involution equator_family (coordinate_loop Z) _ x).
  unfold coordinate_loop. rewrite <- path_forall_pp.
  refine (_ @ path_forall_1 Z). apply ap, path_forall. intro j. apply switch_path_square.
Defined.
Local Instance coord_set : IsHSet (L i) := trunc_el_baut (Z i).
Definition coordinate_projection_antipode
  : axis_projection L i o signed_axis_antipode I L h ==
    functor_join (signs_swap (Z i)) coordinate_equator_flip o axis_projection L i.
Proof.
  exact (@polar_projection_commutes _ (I -> BAut Bool) I (fun b => b) (fun b => b i)
    equator_family (fun b => @axis_projection _ I H0 (label_family b) i (trunc_el_baut (b i)))
    Z (coordinate_loop Z) (fun j => apD10_path_forall _ _ _ j)
    (apD10_path_forall _ _ _ i) h).
Defined.
End Coordinate.

Section Diagonal.
Context `{Univalence} {I : Type} `{Finite I} (inh : merely I)
  (other : forall i, merely (other_axis I i)).
Local Definition labelled (S : BAut Bool) := {Z : BAut Bool & Z <~> S}.
Local Instance labelled_contr (S : BAut Bool) : Contr (labelled S).
Proof.
  exact (contr_equiv' {Z : BAut Bool & Z = S}
    (equiv_functor_sigma_id (fun Z => (path_baut Z S)^-1%equiv))).
Defined.
Local Definition diagram := {S : BAut Bool & I -> labelled S}.
Local Definition sign_at (d : diagram) (i : I) : BAut Bool := (d.2 i).1.
Local Definition pole_set (d : diagram) : BAut Bool := d.1.
Local Definition pole_loop (d : diagram) : d=d := path_sigma_hprop d d (switch_path d.1).
Local Definition loop_over_poles (d : diagram) : ap pole_set (pole_loop d) = switch_path d.1 :=
  ap_pr1_path_sigma_hprop d d _.
Local Definition loop_over_sign (d : diagram) (i : I) :
  ap (fun z => sign_at z i) (pole_loop d) = switch_path (sign_at d i).
Proof.
  pose (k := path_forall (fun z : diagram => sign_at z i) pole_set
    (fun z => path_baut _ _ (z.2 i).2)).
  change ((fun g : diagram -> BAut Bool => ap g (pole_loop d) = switch_path (g d)) (fun z => sign_at z i)).
  rewrite k. exact (loop_over_poles d).
Defined.
Local Instance sign_finite (S : BAut Bool) : Finite S.
Proof.
  baut_reduce. refine (Build_Finite Bool 2 (tr _)). snapply equiv_adjointify.
  - intros [|]; [exact (inr tt)|exact (inl (inr tt))].
  - intros [[[]|[]]|[]]; [exact false|exact true].
  - intros [[[]|[]]|[]]; reflexivity.
  - intros []; reflexivity.
Defined.
Local Definition diagonal_signs (d : diagram) (i : I) : Type := sign_at d i.
Local Definition side (d : diagram) (i : I) : diagonal_signs d i -> pole_set d := (d.2 i).2.
Local Definition boundary (d : diagram) := equator inh other (diagonal_signs d) (side d).
Local Definition to_poles (d : diagram) :
  signed_axis_sphere I (diagonal_signs d) -> Join (pole_set d) (boundary d) :=
    projection_to_poles inh other (diagonal_signs d) (side d).

Context (S : BAut Bool) (L : I -> Type) (h : forall i, merely (L i <~> Bool))
  (which_side : forall i, L i <~> S).
Local Definition marked : diagram := (S; fun i => (two_signs (L i) (h i);which_side i)).
Definition diagonal_equator_flip : boundary marked <~> boundary marked :=
  equiv_transport boundary (pole_loop marked).
Definition diagonal_equator_flip_twice : diagonal_equator_flip o diagonal_equator_flip == idmap.
Proof.
  intro x. refine (transport_involution boundary (pole_loop marked) _ x).
  apply (equiv_inj (equiv_path_sigma_hprop marked marked)^-1%equiv).
  change (ap pole_set (pole_loop marked @ pole_loop marked) = 1).
  rewrite ap_pp, loop_over_poles. apply switch_path_square.
Defined.
Definition diagonal_projection_antipode :
  to_poles marked o signed_axis_antipode I L h ==
  functor_join (signs_swap S) diagonal_equator_flip o to_poles marked :=
  @polar_projection_commutes _ diagram I sign_at pole_set boundary to_poles marked (pole_loop marked)
    (loop_over_sign marked) (loop_over_poles marked) h.
End Diagonal.
