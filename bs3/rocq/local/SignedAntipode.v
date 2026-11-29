From HoTT Require Import Basics Types Truncations.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces.BAut Require Import Bool.
From HoTT.Spaces Require Import Finite.Fin.
Require Import FlagCells FlagDisk FlagOrientation SignedFlags.

Local Open Scope path_scope.

(** Every two-element set has a canonical swap. Applying the full
    signed flag construction to all three swaps defines the antipode. *)
Local Definition sign_type `{Univalence} (A : Type) (h : merely (A <~> Bool)) : BAut Bool :=
  (A; Trunc_functor (-1) path_universe_uncurried h).

Local Definition swap_twice `{Univalence} (Z:BAut Bool) :
  negb_baut_bool Z o negb_baut_bool Z == idmap.
Proof.
  baut_reduce. rewrite negb_baut_bool_bool_negb. intros []; reflexivity.
Defined.

Definition sign_reversal_path `{Univalence} (I : Type) (L : I -> Type)
  (h : forall i, merely (L i <~> Bool)) : L=L :=
  path_forall L L (fun i => path_universe_uncurried (negb_baut_bool (sign_type (L i) (h i)))).

Local Definition sign_reversal_twice `{Univalence} I L h :
  sign_reversal_path I L h @ sign_reversal_path I L h = 1.
Proof.
  unfold sign_reversal_path. rewrite <- path_forall_pp.
  refine (_ @ path_forall_1 L).
  apply ap, path_forall. intro i. rewrite <- path_universe_compose_uncurried.
  refine (_ @ path_universe_1). apply (ap (@path_universe_uncurried _ (L i) (L i))), path_equiv, path_forall. exact (swap_twice (sign_type (L i) (h i))).
Defined.

Definition signed_axis_antipode `{Univalence} (I:Type) (L:I -> Type)
  (h : forall i, merely (L i <~> Bool)) : signed_axis_sphere I L <~> signed_axis_sphere I L :=
  equiv_transport (signed_axis_sphere I) (sign_reversal_path I L h).

Definition signed_axis_antipode_involution `{Univalence} I L h :
  signed_axis_antipode I L h o signed_axis_antipode I L h == idmap.
Proof.
  intro x. unfold signed_axis_antipode.
  refine ((transport_pp (signed_axis_sphere I) _ _ x)^ @ _).
  rewrite sign_reversal_twice. reflexivity.
Defined.

Local Definition bool_signs (I:Type) (i:I) : merely ((fun _:I=>Bool) i <~> Bool) := tr equiv_idmap.

Local Definition sign_swap_bool `{Univalence} : negb_baut_bool (sign_type Bool (tr equiv_idmap)) = equiv_negb.
Proof.
  unfold sign_type. refine (_ @ negb_baut_bool_bool_negb).
  exact (ap (fun p => (negb_baut_bool (Bool;p) : Bool <~> Bool)) (path_ishprop _ _)).
Defined.

Local Definition face_transport {I L L'} (q:L=L') (t:flag_triangle (signed_axis_presentation I L)) :
 transport (fun L => flag_triangle (signed_axis_presentation I L)) q t =
   @exist _ (fun z => other_axis I (snd z))
     ((fun i=> transport idmap (apD10 q i) (fst t.1 i)),snd t.1) t.2.
Proof. destruct q. destruct t as [[f m] j]. reflexivity. Defined.

Local Definition reverse_faces {I} (t:flag_triangle (signed_axis_presentation I (fun _=>Bool))) :
 flag_triangle (signed_axis_presentation I (fun _=>Bool)) := ((fun i=>negb (fst t.1 i),snd t.1);t.2).

Local Definition reverse_faces_transport `{Univalence} I
  (t:flag_triangle (signed_axis_presentation I (fun _=>Bool))) :
 transport flag_triangle (ap (signed_axis_presentation I) (sign_reversal_path I _ (bool_signs I))) t
  = reverse_faces t.
Proof.
  pose (q:=sign_reversal_path I _ (bool_signs I)).
  refine ((transport_compose flag_triangle (signed_axis_presentation I) q t)^ @ face_transport q t @ _).
  destruct t as [[f m] j]. apply (ap (fun h => @exist _ (fun z => other_axis I (snd z)) (h,m) j)).
  apply path_forall. intro i. unfold q, sign_reversal_path. rewrite apD10_path_forall.
  unfold bool_signs. rewrite sign_swap_bool. apply transport_path_universe.
Defined.

Local Definition coords `{Univalence} := SignedFlags.signed_coordinates_with_faces.1.
Local Definition face_equiv `{Funext} := SignedFlags.lf_equiv oE SignedFlags.numbered_face_equiv.
Local Definition chart_map `{Univalence} := equiv_path _ _ (ap flag_realization coords).
Local Definition at_station `{Funext} (k:Station) : flag_triangle SignedFlags.P0 -> Bool :=
 station_flag k o face_equiv^-1.
Local Definition coord_station `{Univalence} (k:Station) (f:flag_triangle full_presentation) :
 at_station k (transport flag_triangle coords f) = station_flag k f.
Proof.
  unfold at_station. rewrite SignedFlags.signed_coordinates_with_faces.2.
  exact (ap (station_flag k) (eissect face_equiv f)).
Defined.

Local Definition spike_to_chart `{Univalence} (k:Station) {Y:Type} (y:Y) (u:idpath y=idpath y) :
 (flag_spike_map SignedFlags.P0 (at_station k) y u) o chart_map =
 flag_spike_map full_presentation (station_flag k) y u.
Proof.
  refine (path_forall _ _ (flag_spike_change coords (at_station k) y u) @ _).
  exact (ap (fun s => flag_spike_map full_presentation s y u) (path_forall _ _ (coord_station k))).
Defined.

Local Definition standard_reverse `{Funext} (f:flag_triangle SignedFlags.P0) :
 at_station k0 (reverse_faces f) = at_station k9 f.
Proof.
  revert f. equiv_intro face_equiv f. destruct f as [[]|[]]; reflexivity.
Defined.

Local Definition numeric_coordinates `{Funext} (Y:Type) :
 {y:Y & idpath y=idpath y} <~> (flag_realization full_presentation -> Y).
Proof.
  refine ((flag_cells_equiv full_presentation Y)^-1 oE Build_Equiv _ _
    (fun c => triangle_spike full_presentation (station_flag k0) c.1 c.2) _).
  refine (isequiv_homotopic (Build_Equiv _ _ _ numeric_spike_is_equiv) _).
  intros [y u]. apply (ap (fun s=>triangle_spike full_presentation s y u)), path_forall.
  intros [[]|[]]; reflexivity.
Defined.

Local Definition axis_coordinates `{Univalence} (Y:Type) :
  {y:Y & idpath y=idpath y} <~> (flag_realization SignedFlags.P0 -> Y).
Proof.
  snapply Build_Equiv.
  - exact (fun c => flag_spike_map SignedFlags.P0 (at_station k0) c.1 c.2).
  - apply (@cancelL_isequiv _ _ _ (equiv_functor_arrow' chart_map (equiv_idmap Y)) _ _).
    refine (isequiv_homotopic (numeric_coordinates Y) _).
    intros [y u]. exact (spike_to_chart k0 y u)^.
Defined.

Local Definition axis_spike_reverse `{Univalence} (Y:Type) (y:Y) (u:idpath y=idpath y) :
 axis_coordinates Y (y;u) o signed_axis_antipode SignedFlags.Axis _ (bool_signs SignedFlags.Axis)
 = axis_coordinates Y (y;u^).
Proof.
  pose (I := SignedFlags.Axis).
  pose (L := fun _ : I=>Bool).
  pose (q := sign_reversal_path I L (bool_signs I)).
  pose (r := ap (signed_axis_presentation I) q).
  change (flag_spike_map SignedFlags.P0 (at_station k0) y u o equiv_transport (signed_axis_sphere I) q = flag_spike_map SignedFlags.P0 (at_station k0) y u^).
  refine (path_forall _ _ (fun x=> ap (flag_spike_map SignedFlags.P0 (at_station k0) y u)
    ((transport_compose flag_realization (signed_axis_presentation I) q x) @ (transport_compose idmap flag_realization r x)))
    @ _).
  refine (path_forall _ _ (flag_spike_change r (at_station k0) y u) @ _).
  assert (m : at_station k0 o transport flag_triangle r = at_station k9).
  { apply path_forall. intro t. exact (ap (at_station k0) (reverse_faces_transport I t) @ standard_reverse t). }
  rewrite m.
  apply (equiv_inj (equiv_functor_arrow' chart_map (equiv_idmap Y))).
  refine (spike_to_chart k9 y u @ _ @ (spike_to_chart k0 y u^)^).
  apply (ap (flag_cells_equiv full_presentation Y)^-1).
  refine (_ @ (opposite_spikes y u^)^).
  exact (ap (triangle_spike full_presentation (station_flag k9) y) (inv_V u)^).
Defined.

(** In coordinates for maps from the sphere to any target, the antipode
    fixes the vertex value and inverts the two-dimensional loop. *)
Definition signed_antipode_coordinates `{Univalence} (Y:Type) :
 {E : {y:Y & idpath y=idpath y} <~> (signed_axis_sphere (Fin 3) (fun _=>Bool) -> Y)
  & forall (y:Y) (u:idpath y=idpath y),
    E (y;u) o signed_axis_antipode (Fin 3) (fun _=>Bool) (bool_signs (Fin 3)) = E (y;u^)}.
Proof.
  pose (C := fun I : Type =>
   {E : {y:Y & idpath y=idpath y} <~> (signed_axis_sphere I (fun _=>Bool) -> Y)
    & forall (y:Y) (u:idpath y=idpath y), E (y;u) o signed_axis_antipode I _ (bool_signs I) = E (y;u^)}).
  exact (transport C (path_universe_uncurried SignedFlags.three_axes)^
           (axis_coordinates Y; axis_spike_reverse Y)).
Defined.
