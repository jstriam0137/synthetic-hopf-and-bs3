From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Algebra.Groups Require Import Group.
Require Import TorsorCoordinates.

Local Open Scope path_scope.
Local Open Scope mc_mult_scope.

(** Extending the structure group of a torsor, using only equivariant
    functions. This also computes the restriction of its associated sets. *)
Section OrbitCoordinates.
Context `{Univalence} {G : Group}.
Definition torsor_action (T : group_torsors G) := T.1.2.
Definition torsor_set (T : group_torsors G) : IsHSet T.1.1.
Proof. destruct T as [T p]. strip_truncations. destruct p. exact _. Defined.
Definition torsor_unit (T : group_torsors G) (x : T.1.1) : torsor_action T mon_unit x = x.
Proof.
  destruct T as [T p]. change (T.2 mon_unit x = x).
  pose proof (torsor_set (T;p)) as s. change (IsHSet T.1) in s.
  revert x. simple refine (Trunc_rec _ p). intro e. destruct e. exact grp_unit_l.
Defined.
Definition torsor_product (T : group_torsors G) (g h : G) (x : T.1.1) :
  torsor_action T (g*h) x = torsor_action T g (torsor_action T h x).
Proof.
  destruct T as [T p]. change (T.2 (g*h) x = T.2 g (T.2 h x)).
  pose proof (torsor_set (T;p)) as s. change (IsHSet T.1) in s.
  revert x. simple refine (Trunc_rec _ p). intro e. destruct e.
  intro x. symmetry. apply grp_assoc.
Defined.
Definition torsor_orbit (T : group_torsors G) (t : T.1.1) : G <~> T.1.1.
Proof.
  refine (Build_Equiv _ _ (fun g => torsor_action T g t) _).
  destruct T as [T p]. revert t. strip_truncations. destruct p. intro t.
  exact (isequiv_group_right_op G t).
Defined.
Definition displacement (T : group_torsors G) (t s : T.1.1) : G :=
  (torsor_orbit T t)^-1 s.
Definition displacement_target (T : group_torsors G) (t s : T.1.1) (g : G) :
  displacement T t (torsor_action T g s) = g * displacement T t s.
Proof.
  apply (equiv_inj (torsor_orbit T t)). refine (eisretr (torsor_orbit T t) _ @ _).
  refine (_ @ (torsor_product T g _ t)^).
  exact (ap (torsor_action T g) (eisretr (torsor_orbit T t) s)^).
Defined.
Definition displacement_source (T : group_torsors G) (t s : T.1.1) (g : G) :
  displacement T (torsor_action T g t) s = displacement T t s * g^.
Proof.
  apply (equiv_inj (torsor_orbit T (torsor_action T g t))).
  refine (eisretr (torsor_orbit T _) _ @ _).
  refine ((eisretr (torsor_orbit T t) s)^ @ _).
  refine (_ @ torsor_product T _ g t).
  exact (ap (fun h => torsor_action T h t) (grp_inv_gV_g _ _)^).
Defined.

Definition torsor_inhabited (T : group_torsors G) : merely T.1.1.
Proof. destruct T as [T p]. strip_truncations. destruct p. exact (tr mon_unit). Defined.
Definition evaluate_at {A : Type} `{IsHSet A} (act : G -> A -> A)
  (unit : forall x, act mon_unit x = x) (mul : forall g h x, act (g*h) x = act g (act h x))
  (T : group_torsors G) (t : T.1.1) : torsor_coordinates G A act T <~> A.
Proof.
  snapply equiv_adjointify.
  - exact (fun f => f.1 t).
  - intro a. exists (fun s => act (displacement T t s) a). intros g s.
    exact (ap (fun h => act h a) (displacement_target T t s g) @ mul g _ a).
  - intro a. refine (ap (fun h => act h a) _ @ unit a).
    apply (equiv_inj (torsor_orbit T t)).
    exact (eisretr (torsor_orbit T t) t @ (torsor_unit T t)^).
  - intro f. apply path_sigma_hprop, path_forall. intro x.
    exact ((f.2 (displacement T t x) t)^ @ ap f.1 (eisretr (torsor_orbit T t) x)).
Defined.
End OrbitCoordinates.

Section Induction.
Context `{Univalence} {G K : Group} (F : GroupHomomorphism G K).
Local Definition left_F (g : G) (k : K) := F g * k.
Local Definition left_F_unit (k : K) : left_F mon_unit k = k :=
  ap (fun l => l * k) (grp_homo_unit F) @ grp_unit_l k.
Local Definition left_F_product (g h : G) (k : K) :
  left_F (g*h) k = left_F g (left_F h k).
Proof. unfold left_F. rewrite grp_homo_op. symmetry. apply grp_assoc. Defined.
Definition extended_points (T : group_torsors G) := torsor_coordinates G K left_F T.
Definition extended_action (T : group_torsors G) (k : K) (u : extended_points T) :
  extended_points T.
Proof.
  exists (fun t => u.1 t * k^). intros g t. rewrite (u.2 g t).
  symmetry. apply grp_assoc.
Defined.
Definition extended_carrier (T : group_torsors G) : labelled_carrier K :=
  (extended_points T; extended_action T).

Local Definition extended_chart : labelled_isom K (extended_carrier (trivial_torsor G))
  (regular_carrier K).
Proof.
  exists (Build_Equiv _ _ (@inv K _) _ oE coordinate_equiv G left_F left_F_unit left_F_product).
  intros k u. change ((u.1 mon_unit * k^)^ = k * (u.1 mon_unit)^).
  rewrite grp_inv_op, grp_inv_inv. reflexivity.
Defined.
Definition extend_torsor (T : group_torsors G) : group_torsors K.
Proof.
  exists (extended_carrier T). destruct T as [T p]. strip_truncations. destruct p.
  apply tr. symmetry. exact ((path_labelled_isom K _ _)^-1 extended_chart).
Defined.
Definition extended_origin : extend_torsor (trivial_torsor G) = trivial_torsor K :=
  (torsor_path_isom K (extend_torsor (trivial_torsor G)) (trivial_torsor K))^-1 extended_chart.

Definition induced_point (T : group_torsors G) (t : T.1.1) : extended_points T.
Proof.
  exists (fun s => F (displacement T t s)). intros g s.
  exact (ap F (displacement_target T t s g) @ grp_homo_op F g _).
Defined.
Definition induced_equivariant (T : group_torsors G) (t : T.1.1) (g : G) :
  induced_point T (torsor_action T g t) = extended_action T (F g) (induced_point T t).
Proof.
  apply path_sigma_hprop, path_forall. intro s.
  refine (ap F (displacement_source T t s g) @ grp_homo_op F _ _ @ _).
  exact (ap (fun k => F (displacement T t s) * k) (grp_homo_inv F g)).
Defined.

Definition restrict_coordinates {A : Type} (act : K -> A -> A) (T : group_torsors G)
  (v : torsor_coordinates K A act (extend_torsor T)) :
  torsor_coordinates G A (fun g => act (F g)) T.
Proof.
  exists (fun t => v.1 (induced_point T t)). intros g t.
  exact (ap v.1 (induced_equivariant T t g) @ v.2 (F g) (induced_point T t)).
Defined.

Definition restriction_equiv {A : Type} `{IsHSet A} (act : K -> A -> A)
  (unit : forall x, act mon_unit x = x)
  (mul : forall k l x, act (k*l) x = act k (act l x)) (T : group_torsors G) :
  torsor_coordinates K A act (extend_torsor T) <~> torsor_coordinates G A (fun g => act (F g)) T.
Proof.
  refine (Build_Equiv _ _ (restrict_coordinates act T) _).
  simple refine (Trunc_rec _ (torsor_inhabited T)). intro t.
  pose (e := evaluate_at act unit mul (extend_torsor T) (induced_point T t)).
  pose (u := fun x => ap (fun k => act k x) (grp_homo_unit F) @ unit x).
  pose (m := fun (g h : G) x => ap (fun k => act k x) (grp_homo_op F g h) @ mul (F g) (F h) x).
  pose (d := evaluate_at (fun g => act (F g)) u m T t).
  exact (@cancelL_isequiv _ _ _ d (restrict_coordinates act T) (equiv_isequiv d) (equiv_isequiv e)).
Defined.
End Induction.
