From HoTT Require Import Basics Types HSet Truncations HFiber.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require BinaryOctahedral OctahedralAction RotationTorsors OctahedralOrbits OctahedralFrames FlagIncidence.
Require Import SignedFlags FlagCells FanCollapse Hemisphere TorsorCoordinates.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

(** A simplex is strictly on one side of a body diagonal when all
    its corners agree on that side. Mixed edges and mixed triangular
    faces lie on the subdivided hexagonal equator. *)
Section Consensus.
Context `{Funext} {A S : Type} `{Finite A, Finite S}.
Context (inh : merely A) (f : A -> S).
Local Notation constant := {s : S & forall a, f a = s}.
Local Instance unique_consensus : IsHProp constant.
Proof.
  apply hprop_allpath. intros [s p] [t q]. apply path_sigma_hprop.
  simple refine (Trunc_rec _ inh). intro a. exact ((p a)^ @ q a).
Defined.
Local Definition test : Decidable constant := decidable_finite_hprop _.
Definition consensus : cap_label S := match test with inl r => inl r.1 | inr _ => inr tt end.
Definition consensus_member (a : A) : compatible (inl (f a)) consensus.
Proof. unfold consensus. destruct test as [r|n]; [exact (r.2 a) | exact tt]. Defined.
End Consensus.

Local Definition shared_label {S : Type} `{IsHSet S} (x y : cap_label S) (s : S) :
  compatible (inl s) x -> compatible (inl s) y -> compatible x y.
Proof. destruct x as [a|[]], y as [b|[]]; intros p q; try exact tt. exact (p^ @ q). Defined.

Section MarkedDiagonal.
Context `{Funext} {I S : Type} `{Finite I, Finite S} (inh : merely I)
  (other : forall m : I, merely (other_axis I m))
  (L : I -> Type) (side_of : forall i, L i -> S).
Local Notation P := (signed_axis_presentation I L).
Local Instance other_finite (m : I) : Finite (other_axis I m).
Proof. unfold other_axis. exact (finite_sigma (fun j => j <> m)). Defined.
Local Definition edge_color (m : I) (u : forall j : other_axis I m, L j.1) : cap_label S :=
  consensus (other m) (fun j => side_of j.1 (u j)).
Local Definition face_color (f : forall j, L j) : cap_label S :=
  consensus inh (fun j => side_of j (f j)).
Definition diagonal_color (v : flag_vertex P) : cap_label S :=
  match v with
  | inl z => inl (side_of z.1 z.2)
  | inr (inl z) => edge_color z.1 z.2
  | inr (inr f) => face_color f
  end.
Definition diagonal_edge (z : flag_edge P) :
  compatible (diagonal_color (flag_src P z)) (diagonal_color (flag_tgt P z)).
Proof.
  destruct z as [[[m u] j]|[[f m]|[f j]]].
  - exact (consensus_member (other m) (fun t => side_of t.1 (u t)) j).
  - change (compatible (edge_color m (fun t => f t.1)) (face_color f)).
    assert (hp : IsHProp (compatible (edge_color m (fun t => f t.1)) (face_color f))).
    { destruct (edge_color m (fun t => f t.1)) as [s|[]], (face_color f) as [t|[]]; exact _. }
    simple refine (Trunc_rec _ (other m)). intro j.
    refine (shared_label _ _ (side_of j.1 (f j.1)) _ _).
    + exact (consensus_member (other m) (fun t => side_of t.1 (f t.1)) j).
    + exact (consensus_member inh (fun t => side_of t (f t)) j.1).
  - exact (consensus_member inh (fun t => side_of t (f t)) j).
Defined.
Definition diagonal_triangle (t : flag_triangle P) :
  meets_cap (diagonal_color (flag_src P (flag_first P t)))
    (diagonal_color (flag_tgt P (flag_first P t))) (diagonal_color (flag_tgt P (flag_last P t))).
Proof. exact tt. Defined.
Definition equator := equator_graph diagonal_color.
Definition projection_to_poles : signed_axis_sphere I L -> Join S equator :=
  projection diagonal_color diagonal_edge diagonal_triangle.

End MarkedDiagonal.

Module RotatingDiagonal.
Module R := RotationTorsors.RotationTorsors.
Module M := OctahedralOrbits.OctahedralOrbits.
Module OA := OctahedralAction.OctahedralAction.
Module W := OctahedralFrames.OctahedralFrames.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.
Definition oriented := (M.diagonal * Bool)%type.
Definition act (r : R.rotation) (side : oriented) : oriented :=
  (M.act r (fst side), BinaryOctahedral.BinaryOctahedral.eqb (snd side) (M.image_sign r (fst side) OA.x_axis)).
Definition choose (d : M.diagonal) (v : OA.vertex) : oriented :=
  (d, BinaryOctahedral.BinaryOctahedral.eqb (snd v) (M.positive d (fst v))).
Definition oriented_unit (side : oriented) : act R.identity side = side.
Proof. destruct side as [[[|] [|]] [|]]; reflexivity. Defined.
Definition oriented_mul (r s : R.rotation) (side : oriented) :
  act (R.compose r s) side = act r (act s side).
Proof.
  destruct side as [d [|]]; apply BinaryOctahedral.BinaryOctahedral.eqb_sound; OA.enumerate_by M.all_diag_sound d;
  OA.enumerate_by R.all_rot_sound s; OA.enumerate_by R.all_rot_sound r; reflexivity.
Qed.
Definition choose_equivariant (r : R.rotation) (d : M.diagonal) (v : OA.vertex) :
  choose (M.act r d) (R.act r v) = act r (choose d v).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.each_vertex v. OA.enumerate_by M.all_diag_sound d.
  OA.enumerate_by R.all_rot_sound r. reflexivity.
Qed.
Definition faces (T : R.base) := torsor_coordinates R.rotation_group oriented act T.
Definition forget (T : R.base) : faces T -> M.diagonals T :=
  map_coordinates R.rotation_group fst (fun r side => idpath) T.
Definition poles (T : R.base) (d : M.diagonals T) := hfiber (forget T) d.
Definition selected `{Funext} (T : R.base) (d : M.diagonals T) (v : R.vertices T) : poles T d.
Proof.
  unshelve eexists.
  - exists (fun t => choose (d.1 t) (v.1 t)). intros r t.
    rewrite (d.2 r t), (v.2 r t). apply choose_equivariant.
  - apply path_sigma_hprop, path_forall; reflexivity.
Defined.
Definition pole_chart `{Funext} (d : M.diagonals R.origin) : poles R.origin d <~> Bool.
Proof.
  refine (_ oE coordinate_fiber_equiv R.rotation_group act M.act oriented_unit M.unit_action
    oriented_mul M.product_action fst (fun r side => idpath) d).
  set (j := eval_coordinates _ _). snapply equiv_adjointify.
  - exact (fun v => snd v.1).
  - exact (fun b => ((j,b);idpath)).
  - reflexivity.
  - intros [[k b] p]. cbn in p. destruct p. reflexivity.
Defined.
Local Definition bool_finite : Finite Bool.
Proof.
  refine (Build_Finite Bool 2 (tr _)). snapply equiv_adjointify.
  - intros [|]; [exact (inr tt)|exact (inl (inr tt))].
  - intros [[[]|[]]|[]]; [exact false|exact true].
  - intros [[[]|[]]|[]]; reflexivity.
  - intros []; reflexivity.
Defined.
Local Instance finite_poles `{Funext} (T : R.base) (d : M.diagonals T) : Finite (poles T d).
Proof.
  destruct T as [T p]. revert d. strip_truncations. destruct p. intro d.
  exact (finite_equiv' Bool (pole_chart d)^-1%equiv bool_finite).
Defined.
Local Instance finite_axes `{Funext} (T : R.base) : Finite (R.axes T).
Proof.
  destruct T as [T p]. strip_truncations. destruct p. exact (finite_equiv' (Fin 3) R.axes_at_origin^-1%equiv _).
Defined.
Local Definition axes_inhabited `{Funext} (T : R.base) : merely (R.axes T).
Proof. destruct T as [T p]. strip_truncations. destruct p. exact (tr (R.axes_at_origin^-1 OA.x_axis)). Defined.
Local Definition others_exist `{Univalence} (T : R.base) (m : R.axes T) : merely (other_axis (R.axes T) m).
Proof.
  pose proof (R.shape_locally T) as e. strip_truncations. revert m.
  change (forall m : (R.shape T).1, merely (other_axis (R.shape T).1 m)). rewrite e. intro m.
  apply tr. destruct (dec (OA.x_axis=m)) as [p|p].
  - exists OA.y_axis. rewrite <- p. intro h. discriminate h.
  - exact (OA.x_axis;p).
Defined.
Definition side_at `{Funext} (T : R.base) (d : M.diagonals T) (i : R.axes T) (s : R.signs T i) :=
  selected T d s.1.
Definition equatorial_polygon `{Univalence} (T : R.base) (d : M.diagonals T) :=
  equator (axes_inhabited T) (others_exist T) (R.signs T) (side_at T d).
Definition polar_map `{Univalence} (T : R.base) (d : M.diagonals T) :
  W.sphere T -> Join (poles T d) (equatorial_polygon T d) :=
  projection_to_poles (axes_inhabited T) (others_exist T) (R.signs T) (side_at T d).

Local Definition sign_permutation (b : Bool) : Bool <~> Bool.
Proof.
  refine (Build_Equiv Bool Bool (fun t => @BinaryOctahedral.BinaryOctahedral.eqb Bool decidable_paths_bool t b) _).
  apply isequiv_involution. destruct b; intros []; reflexivity.
Defined.
Definition orientation_at_vertex `{Funext} (T : R.base) (d : M.diagonals T) (i : R.axes T) :
  R.signs T i <~> poles T d.
Proof.
  refine (Build_Equiv _ _ (side_at T d i) _).
  destruct T as [T p]. revert d i. strip_truncations. destruct p. intros d i.
  refine (@cancelL_isequiv _ _ _ (pole_chart d) (side_at R.origin d i) (equiv_isequiv (pole_chart d)) _).
  pose (sign := M.positive (M.diagonals_at_origin d) (R.axes_at_origin i)).
  refine (@isequiv_homotopic _ _ (sign_permutation sign oE R.signs_at_origin i)
    (pole_chart d o side_at R.origin d i) _ _).
  intros [v p]. destruct p. reflexivity.
Defined.
End RotatingDiagonal.
