(** Integral additive cohomology of the cone of any S^15 -> S^8.
    The four proof sections come from the validated grid manuscript.
    See README.md in this directory for source members and hashes. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres Colimits.Pushout
  Homotopy.Suspension Modalities.ReflectiveSubuniverse Homotopy.HomotopyGroup
  Spaces.Int Spaces.Nat.Core Algebra.Groups.Group Algebra.AbGroups.AbelianGroup
  Algebra.AbGroups.Z Homotopy.EMSpace.
From HoTT.WildCat Require Import Core Equiv.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section SphericalAttachment.
  Context (attaching_map : Sphere@{Set} 15 -> Sphere@{Set} 8).

(** Collapse the bottom of a one-cell attachment. Pasting the two pushouts
    reduces the quotient to a suspension of the actual attaching domain. *)
Definition attachment_quotient {A B : Type} (f : A -> B) :
  Pushout (pushr' (const_tt A) f) (const_tt B) <~> Susp A.
Proof.
  refine (_ oE equiv_pushout_assoc (const_tt A) f (fun b : B => b) (const_tt B)).
  srefine (equiv_pushout (equiv_idmap A) (equiv_idmap Unit) _ _ _).
  - exact (Build_Equiv _ _ (pushr' (fun b : B => b) (const_tt B)) _)^-1%equiv.
  - intros a; reflexivity.
  - intros a; apply path_unit.
Defined.

(** The inclusion of the bottom has the connectivity of the attaching
    sphere. Express it as a pushout of the collapse of that sphere. *)
Definition connected_attachment_bottom (n : trunc_index) {A B : Type}
  (f : A -> B) (c : IsConnected n A) :
  IsConnMap n (pushr' (const_tt A) f).
Proof.
  pose (cobase := functor_pushout (f:=fun x : A => x) (g:=f)
    (f':=const_tt A) (g':=f) idmap (const_tt A) idmap
    (fun _ => idpath) (fun _ => idpath)).
  change (IsConnMap n (cobase o pushr' (fun x : A => x) f)).
  refine (@conn_map_compose n _ _ _ (pushr' (fun x : A => x) f) cobase
    (@conn_map_isequiv n _ _ _ (isequiv_pushout_isequiv (fun x : A => x) f)) _).
  unfold cobase.
  exact (@conn_map_functor_pushout n _ _ _ _ _ _ (fun x : A => x) f
    (const_tt A) f idmap (const_tt A) idmap (fun _ => idpath) (fun _ => idpath)
    (@conn_map_isequiv n A A idmap _) (@conn_map_to_unit_isconnected n A c)
    (@conn_map_isequiv n B B idmap _)).
Defined.

Section OctonionicCofiber.
  Context `{Univalence}.
  Definition attachment : Type :=
    Pushout (const_tt (Sphere@{Set} 15)) attaching_map.
  Definition bottom8 : Sphere@{Set} 8 -> attachment := pushr.
  Definition cone_vertex : attachment := pushl tt.
  Definition attaching_path (x : Sphere@{Set} 15) :
    cone_vertex = bottom8 (attaching_map x) := pglue x.

  Definition attachment_maps (Z : Type) : (attachment -> Z) <~>
    {d : (Unit -> Z) * (Sphere@{Set} 8 -> Z) &
      forall x : Sphere@{Set} 15, fst d tt = snd d (attaching_map x)}
    := equiv_pushout_unrec _ _ _.

  Definition bottom_quotient : Type := Pushout bottom8 (const_tt (Sphere@{Set} 8)).
  Definition relative_top_cell : bottom_quotient <~> Sphere@{Set} 16 :=
    attachment_quotient attaching_map.

  Definition bottom_connected : IsConnMap 14 bottom8 :=
    connected_attachment_bottom 14 attaching_map (isconnected_sn 13).

  Definition bottom_restriction (Z : Type) (t : IsTrunc 14 Z) :
    (attachment -> Z) <~> (Sphere@{Set} 8 -> Z)
    := @equiv_o_conn_map 14 _ _ _ bottom8 bottom_connected
         (fun _ => Z) (fun _ => t).
End OctonionicCofiber.

Section Classes.
  Context `{Univalence}.
  Definition based_attachment : pType :=
    [attachment, bottom8 (point (psphere@{Set} 8))].

  Definition reduced_integral_classes (n : nat) (X : pType) : Type :=
    Tr 0 (X ->* K(abgroup_Z, n)).

  Definition sphere_integral_representatives (n : nat) :
      (psphere@{Set} n ->* K(abgroup_Z, n)) <~> Int :=
    (pequiv_loops_em_g abgroup_Z n)^-1%equiv
      oE (pmap_from_psphere_iterated_loops n K(abgroup_Z, n)).

  Definition sphere_integral_classes (n : nat) :
    reduced_integral_classes n (psphere@{Set} n) <~> Int :=
    (equiv_tr 0 Int)^-1%equiv oE Trunc_functor_equiv 0 (sphere_integral_representatives n).

  Definition pointed_bottom_restriction (Z : pType) (t : IsTrunc 14 Z)
    : (based_attachment ->* Z) <~> (psphere@{Set} 8 ->* Z).
  Proof.
    refine (issig_pmap _ _ oE _ oE (issig_pmap _ _)^-1%equiv).
    exact (equiv_functor_sigma_pb (Q:= fun g => g (point (psphere@{Set} 8)) = point Z)
      (bottom_restriction Z t)).
  Defined.

  Definition lower_integral_classes : reduced_integral_classes 8 based_attachment <~> Int.
  Proof.
    refine (sphere_integral_classes 8 oE Trunc_functor_equiv 0 (pointed_bottom_restriction _ _)).
  Defined.

  Definition cone_fillings {A : Type} {B : pType} (f : A -> B) {Y : pType}
    (g : B ->* Y) := {h : Unit -> Y & forall a : A, h tt = g (f a)}.

  Definition based_cone_maps {A : Type} {B : pType} (f : A -> B) (Y : pType)
    : ([Pushout (const_tt A) f, pushr (point B)] ->* Y)
    <~> {g : B ->* Y & cone_fillings f g}.
  Proof.
    refine (_ oE equiv_functor_sigma_pb
      (Q:=fun d => snd d.1 (point B) = point Y)
      (equiv_pushout_unrec (const_tt A) f Y) oE
      (issig_pmap [Pushout (const_tt A) f, pushr (point B)] Y)^-1%equiv).
    srefine (equiv_adjointify _ _ _ _).
    - intros [[[h g] l] u]; exact (Build_pMap g u; (h; l)).
    - intros [[g u] [h l]]; exact (((h,g); l);u).
    - intros [[g u] [h l]]; reflexivity.
    - intros [[[h g] l] u]; reflexivity.
  Defined.

  Definition connected_fiber_truncations (n : trunc_index) {G : Type}
    (s : IsConnected (Tr (trunc_S n)) G) (g : G)
    (Q : G -> Type) : Tr n (Q g) <~> Tr n {b : G & Q b}.
  Proof.
    refine (_ oE Trunc_functor_equiv n (equiv_contr_sigma (fun _ : Unit => Q g))^-1%equiv).
    pose (k := functor_sigma (P:=fun _ : Unit => Q g) (Q:=Q) (unit_name g)
      (fun _ => idmap)).
    assert (ck : IsConnMap (Tr n) k).
    { exact (@conn_map_functor_sigma (Tr n) Unit G (fun _ => Q g) Q (unit_name g)
        (fun _ => idmap) (fun _ => @conn_map_isequiv (Tr n) _ _ idmap _)
        (@conn_point_incl _ n G g s)). }
    exact (Build_Equiv _ _ (Trunc_functor n k) (@O_inverts_conn_map (Tr n) _ _ k ck)).
  Defined.

  Definition cone_truncations (n : trunc_index) {A : Type} {B : pType} (f : A -> B) (Y : pType)
    (c : IsConnected (Tr (trunc_S n)) (B ->* Y)) :
    Tr n ([Pushout (const_tt A) f, pushr (point B)] ->* Y)
      <~> Tr n {h : Unit -> Y & forall a : A, h tt = point Y} :=
    (connected_fiber_truncations n c (@pconst B Y) (cone_fillings f))^-1%equiv
      oE Trunc_functor_equiv n (based_cone_maps f Y).

  Definition high_cone_classes {A : Type} {B : pType} (f : A -> B) (Y : pType)
    (c : IsConnected (Tr 1) (B ->* Y)) :
    Tr 0 ([Pushout (const_tt A) f, pushr (point B)] ->* Y)
      <~> Tr 0 {h : Unit -> Y & forall a : A, h tt = point Y}.
  Proof.
    exact (cone_truncations 0 f Y c).
  Defined.

  Definition repoint_suspension (A Y : pType) :
    ([Susp A, South] ->* Y) <~> ([Susp A, North] ->* Y).
  Proof.
    refine (issig_pmap _ _ oE _ oE (issig_pmap _ _)^-1%equiv).
    exact (equiv_functor_sigma_id (fun g : Susp A -> Y =>
      equiv_concat_l (ap g (merid (point A))) (point Y))).
  Defined.

  Definition sphere_map_as_loops (n : nat) (Y : pType) :
    (psphere@{Set} n ->* Y) <~> iterated_loops n Y :=
    pmap_from_psphere_iterated_loops n Y.
  Local Opaque sphere_map_as_loops.

  Definition connected_sphere_maps (n : nat) (d : trunc_index) (Y : pType)
    (c : IsConnected (Tr d) (iterated_loops n Y)) :
    IsConnected (Tr d) (psphere@{Set} n ->* Y) :=
    @isconnected_equiv' (Tr d) (iterated_loops n Y) (psphere@{Set} n ->* Y)
      (sphere_map_as_loops n Y)^-1%equiv c.

  Fixpoint raise_connectivity (n : nat) (d : trunc_index) : trunc_index :=
    match n with O => d | S k => raise_connectivity k (trunc_S d) end.

  Fixpoint connected_iterated_loops (n : nat) (d : trunc_index) (Y : pType) :
    IsConnected (Tr (raise_connectivity n d)) Y ->
    IsConnected (Tr d) (iterated_loops n Y) :=
    match n with
    | O => fun c => c
    | S k => fun c => @isconnected_paths H d (iterated_loops k Y)
      (connected_iterated_loops k (trunc_S d) Y c) (point _) (point _)
    end.

  Definition connected_eight_sphere_maps (Y : pType) (c : IsConnected (Tr 15) Y) :
    IsConnected (Tr 1) (psphere@{Set} 8 ->* Y) :=
    connected_sphere_maps 8 1 Y
      (@isconnected_pred_add 4 1 (iterated_loops 8 Y) (connected_iterated_loops 8 7 Y c)).

  Definition high_bottom_connected :=
    connected_eight_sphere_maps K(abgroup_Z,16) (isconnected_em (G:=abgroup_Z) 15).

  Definition upper_integral_classes : reduced_integral_classes 16 based_attachment <~> Int.
  Proof.
    refine (sphere_integral_classes 16 oE
      Trunc_functor_equiv 0 (repoint_suspension (psphere@{Set} 15) K(abgroup_Z, 16)) oE _).
    refine ((@high_cone_classes (Sphere@{Set} 15) pUnit (const_tt _) K(abgroup_Z,16) _)^-1%equiv oE _).
    exact (@high_cone_classes (Sphere@{Set} 15) (psphere@{Set} 8)
      attaching_map K(abgroup_Z, 16) high_bottom_connected).
  Defined.

  Definition lower_one : reduced_integral_classes 8 based_attachment :=
    lower_integral_classes^-1 1%int.
  Definition upper_one : reduced_integral_classes 16 based_attachment :=
    upper_integral_classes^-1 1%int.
  Definition lower_one_coordinate : lower_integral_classes lower_one = 1%int :=
    eisretr lower_integral_classes _.
  Definition upper_one_coordinate : upper_integral_classes upper_one = 1%int :=
    eisretr upper_integral_classes _.
End Classes.

Section IntegralGroups.
  Context `{Univalence}.
  Definition reduced_integral_group (n : nat) (X : pType) : Group :=
    Pi 1 (X ->** K(abgroup_Z, S n)).

  Definition group_class_equiv (n : nat) (X : pType) :
    reduced_integral_group n X <~> reduced_integral_classes n X.
  Proof.
    refine (Trunc_functor_equiv 0 _).
    exact ((pequiv_pequiv_postcompose (pequiv_loops_em_em abgroup_Z n)^-1*)
      o*E equiv_loops_ppforall (fun _ : X => K(abgroup_Z, S n))).
  Defined.

  Fixpoint sphere_shift (n : nat) :
    K(abgroup_Z,1) <~>* iterated_loops n K(abgroup_Z, S n) :=
    match n with
    | O => pequiv_pmap_idmap
    | S m => (unfold_iterated_loops' m K(abgroup_Z, S (S m)))^-1*
        o*E (emap (iterated_loops m) (pequiv_loops_em_em abgroup_Z (S m)))
        o*E sphere_shift m
    end.

  Definition sphere_integral_group (n : nat) :
    GroupIsomorphism (reduced_integral_group n (psphere@{Set} n)) abgroup_Z :=
    grp_iso_compose (grp_iso_inverse (equiv_g_pi_n_em abgroup_Z 0))
      (groupiso_pi_functor 0 ((sphere_shift n)^-1* o*E
        pmap_from_psphere_iterated_loops n K(abgroup_Z,S n))).

  Definition based_restriction (Y : pType) (t : IsTrunc 14 Y) :
    (based_attachment ->** Y) <~>* (psphere@{Set} 8 ->** Y) :=
    Build_pEquiv' (pointed_bottom_restriction Y t) idpath.
  Definition lower_integral_group : GroupIsomorphism
    (reduced_integral_group 8 based_attachment) abgroup_Z :=
    grp_iso_compose (sphere_integral_group 8)
      (groupiso_pi_functor 0 (based_restriction K(abgroup_Z,9) _)).

  Definition flat_filling (A : Type) (Y : pType) :
    {h : Unit -> Y & forall a : A, h tt = point Y} :=
    (fun _ => point Y; fun _ => idpath).

  Definition cone_maps_constant {A : Type} {B : pType} (f : A -> B) (Y : pType) :
    based_cone_maps f Y pconst = (@pconst B Y; flat_filling A Y).
  Proof.
    apply (ap (fun l : forall a : A, point Y = point Y =>
      (@pconst B Y; (fun _ : Unit => point Y; l)) : {g : B ->* Y & cone_fillings f g})).
    apply path_forall; intro a; apply ap_const.
  Defined.

  Definition based_cone_truncations (n : trunc_index) {A : Type} {B : pType}
    (f : A -> B) (Y : pType) (c : IsConnected (Tr (trunc_S n)) (B ->* Y)) :
    pTr n ([Pushout (const_tt A) f, pushr (point B)] ->** Y)
    <~>* [Tr n {h : Unit -> Y & forall a : A, h tt = point Y}, tr (flat_filling A Y)].
  Proof.
    refine (Build_pEquiv' (cone_truncations n f Y c) _).
    refine (ap (connected_fiber_truncations n c (@pconst B Y) (cone_fillings f))^-1
      (ap tr (cone_maps_constant f Y)) @ _).
    exact (eissect (connected_fiber_truncations n c (@pconst B Y) (cone_fillings f))
      (tr (flat_filling A Y))).
  Defined.

  Definition top_mapping_truncation (Y : pType)
    (c : IsConnected (Tr 2) (psphere@{Set} 8 ->* Y)) :
    pTr 1 (based_attachment ->** Y) <~>* pTr 1 (psphere@{Set} 16 ->** Y).
  Proof.
    pose (flip := (Build_pEquiv' (equiv_susp_neg (Sphere@{Set} 15)) idpath :
      [Susp (Sphere@{Set} 15), North] <~>* [Susp (Sphere@{Set} 15), South])).
    refine (pequiv_ptr_functor 1 (pequiv_pequiv_precompose (C:=Y) flip) o*E _).
    refine ((@based_cone_truncations 1 (Sphere@{Set} 15) pUnit (const_tt _) Y _)^-1* o*E _).
    exact (@based_cone_truncations 1 (Sphere@{Set} 15) (psphere@{Set} 8)
      attaching_map Y c).
  Defined.

  Definition high_bottom_connected_two :
    IsConnected (Tr 2) (psphere@{Set} 8 ->* K(abgroup_Z,17)) :=
    connected_sphere_maps 8 2 K(abgroup_Z,17)
      (@isconnected_pred_add 4 2 _ (connected_iterated_loops 8 8 K(abgroup_Z,17)
        (isconnected_em (G:=abgroup_Z) 16))).

  Definition upper_integral_group : GroupIsomorphism
    (reduced_integral_group 16 based_attachment) abgroup_Z :=
    grp_iso_compose (sphere_integral_group 16)
      (grp_iso_compose (grp_iso_inverse (grp_iso_pi_Tr 0 (psphere@{Set} 16 ->** K(abgroup_Z,17))))
        (grp_iso_compose (groupiso_pi_functor 0
          (top_mapping_truncation K(abgroup_Z,17) high_bottom_connected_two))
          (grp_iso_pi_Tr 0 (based_attachment ->** K(abgroup_Z,17))))).

  Definition integer_basis {G : Group} (e : GroupIsomorphism G abgroup_Z) : G :=
    grp_iso_inverse e 1%int.
  Definition basis_multiple {G : Group} (e : GroupIsomorphism G abgroup_Z) (n : Int) :
    grp_pow (integer_basis e) n = grp_iso_inverse e n.
  Proof.
    refine ((grp_pow_natural (grp_iso_inverse e) n 1%int)^ @ _).
    exact (ap (grp_iso_inverse e) (abgroup_Z_ab_mul n 1%int @ int_mul_1_r n)).
  Defined.
  Definition basis_generates {G : Group} (e : GroupIsomorphism G abgroup_Z) :
    IsEquiv (grp_pow (integer_basis e)) :=
    isequiv_homotopic (grp_iso_inverse e) (fun n => (basis_multiple e n)^).

  Definition degree8_generator := integer_basis lower_integral_group.
  Definition degree16_generator := integer_basis upper_integral_group.
  Definition degree8_generates : IsEquiv (grp_pow degree8_generator) :=
    basis_generates lower_integral_group.
  Definition degree16_generates : IsEquiv (grp_pow degree16_generator) :=
    basis_generates upper_integral_group.

  Definition all_evaluations (X Y : pType) :
    {y : Y & {g : X -> Y & g (point X) = y}} <~> (X -> Y).
  Proof.
    srefine (equiv_adjointify (fun d => d.2.1) (fun g => (g (point X); (g; idpath))) _ _).
    - intro g; reflexivity.
    - intros [y [g p]]; destruct p; reflexivity.
  Defined.

  Definition pointed_to_free (n : trunc_index) (X Y : pType)
    (c : IsConnected (Tr (trunc_S n)) Y) :
    pTr n (X ->** Y) <~>* pTr n [X -> Y, fun _ => point Y].
  Proof.
    exact (Build_pEquiv' (Trunc_functor_equiv n (all_evaluations X Y) oE
      connected_fiber_truncations n c (point Y) (fun y => {g : X -> Y & g (point X) = y})
      oE Trunc_functor_equiv n (issig_pmap X Y)^-1%equiv) idpath).
  Defined.

  Definition integral_group (n : nat) (X : pType) : Group :=
    Pi 1 [X -> K(abgroup_Z, S n), fun _ => point K(abgroup_Z, S n)].

  Definition integral_class_equiv (n : nat) (X : pType) :
    integral_group n X <~> Tr 0 (X -> K(abgroup_Z,n)).
  Proof.
    refine (Trunc_functor_equiv 0 (_ oE (equiv_path_forall _ _)^-1%equiv)).
    exact (equiv_functor_forall_id (fun _ : X => (pequiv_loops_em_em abgroup_Z n)^-1%equiv)).
  Defined.

  Definition forget_basepoint_group (n : nat) (X : pType)
    (c : IsConnected (Tr 2) K(abgroup_Z, S n)) :
    GroupIsomorphism (reduced_integral_group n X) (integral_group n X) :=
    grp_iso_compose (grp_iso_inverse (grp_iso_pi_Tr 0 _))
      (grp_iso_compose (groupiso_pi_functor 0 (pointed_to_free 1 X _ c))
        (grp_iso_pi_Tr 0 _)).

  Definition degree8 : GroupIsomorphism (integral_group 8 based_attachment) abgroup_Z :=
    grp_iso_compose lower_integral_group
      (grp_iso_inverse (forget_basepoint_group 8 based_attachment
        (@isconnected_pred_add 4 2 _ (isconnected_em (G:=abgroup_Z) 8)))).
  Definition degree16 : GroupIsomorphism (integral_group 16 based_attachment) abgroup_Z :=
    grp_iso_compose upper_integral_group
      (grp_iso_inverse (forget_basepoint_group 16 based_attachment
        (@isconnected_pred_add 12 2 _ (isconnected_em (G:=abgroup_Z) 16)))).

  Definition u : integral_group 8 based_attachment := integer_basis degree8.
  Definition v : integral_group 16 based_attachment := integer_basis degree16.
  Definition u_generates : IsEquiv (grp_pow u) := basis_generates degree8.
  Definition v_generates : IsEquiv (grp_pow v) := basis_generates degree16.
End IntegralGroups.

Section OtherDegrees.
  Context `{Univalence}.
  Definition sphere_class_loops (k n : nat) :
    reduced_integral_classes n (psphere@{Set} k) <~> Tr 0 (iterated_loops k K(abgroup_Z,n)) :=
    Trunc_functor_equiv 0 (sphere_map_as_loops k K(abgroup_Z,n)).

  Definition lower_both_indices (k n : nat) :
    reduced_integral_classes (S n) (psphere@{Set} (S k)) <~>
    reduced_integral_classes n (psphere@{Set} k) :=
    (sphere_class_loops k n)^-1%equiv oE
    Trunc_functor_equiv 0 ((emap (iterated_loops k) (pequiv_loops_em_em abgroup_Z n)^-1*)
      o*E unfold_iterated_loops' k K(abgroup_Z,S n)) oE
    sphere_class_loops (S k) (S n).

  Fixpoint loops_of_contraction (k : nat) (Y : pType) (c : Contr Y) :
    Contr (iterated_loops k Y) :=
    match k with
    | O => c
    | S l => @contr_paths_contr _ (loops_of_contraction l Y c) (point _) (point _)
    end.

  Definition positive_sphere_discrete (k : nat) :
    Contr (reduced_integral_classes 0 (psphere@{Set} (S k))).
  Proof.
    pose (shift := Trunc_functor_equiv 0 (unfold_iterated_loops' k K(abgroup_Z,0))
      oE sphere_class_loops (S k) 0).
    refine (@contr_equiv' _ _ shift^-1%equiv _).
    exact (@isconnected_contr (Tr 0) _ (loops_of_contraction k (loops K(abgroup_Z,0))
      (contr_inhabited_hprop _ idpath))).
  Defined.

  Fixpoint sphere_off_degree (k : nat) : forall n : nat, (k = n -> Empty) ->
    Contr (reduced_integral_classes n (psphere@{Set} k)).
  Proof.
    destruct k as [|k]; intros [|n] diff.
    - exact (Empty_rec (diff idpath)).
    - exact (@contr_equiv' _ _ (sphere_class_loops 0 (S n))^-1%equiv
        (is0connected_em (G:=abgroup_Z) n)).
    - exact (positive_sphere_discrete k).
    - exact (@contr_equiv' _ _ (lower_both_indices k n)^-1%equiv
        (sphere_off_degree k n (fun p => diff (ap S p)))).
  Defined.

  Definition lower_off_degree (n : nat) (t : IsTrunc 14 K(abgroup_Z,n)) (h : 8%nat = n -> Empty) :
    Contr (reduced_integral_classes n based_attachment) :=
    @contr_equiv' _ _ (Trunc_functor_equiv 0 (pointed_bottom_restriction K(abgroup_Z,n) t))^-1%equiv
      (sphere_off_degree 8 n h).

  Definition upper_off_degree (n : nat) (c : IsConnected (Tr 1) (psphere@{Set} 8 ->* K(abgroup_Z,n)))
    (h : 16%nat = n -> Empty) : Contr (reduced_integral_classes n based_attachment).
  Proof.
    pose (top := Trunc_functor_equiv 0 (repoint_suspension (psphere@{Set} 15) K(abgroup_Z,n))
      oE (@high_cone_classes H (Sphere@{Set} 15) pUnit (const_tt _) K(abgroup_Z,n) _)^-1%equiv
      oE @high_cone_classes H (Sphere@{Set} 15) (psphere@{Set} 8)
        attaching_map K(abgroup_Z,n) c).
    exact (@contr_equiv' _ _ top^-1%equiv (sphere_off_degree 16 n h)).
  Defined.

  Definition high_connected (k : nat) :
    IsConnected (Tr 1) (psphere@{Set} 8 ->* K(abgroup_Z,S (nat_add 9 k))) :=
    connected_sphere_maps 8 1 K(abgroup_Z,S (nat_add 9 k))
      (connected_iterated_loops 8 1 K(abgroup_Z,S (nat_add 9 k))
        (@isconnected_O_leq (Tr 9) (Tr (nat_add 9 k)) (@O_leq_Tr_leq (nat_add 9 k) 9 tt)
          _ (isconnected_em (G:=abgroup_Z) (nat_add 9 k)))).

  Local Definition classes_off_degrees (n : nat) (not8 : 8%nat = n -> Empty) (not16 : 16%nat = n -> Empty) :
    Contr (reduced_integral_classes n based_attachment).
  Proof.
    do 10 (destruct n as [|n]; [exact (lower_off_degree _ _ not8)|]).
    exact (upper_off_degree _ (high_connected n) not16).
  Defined.
  Definition all_off_degrees (n : nat) (not8 : 8%nat = n -> Empty) (not16 : 16%nat = n -> Empty) :
    Contr (reduced_integral_group n based_attachment) :=
    @contr_equiv' (reduced_integral_classes n based_attachment)
      (reduced_integral_group n based_attachment) (group_class_equiv n based_attachment)^-1%equiv
      (classes_off_degrees n not8 not16).

  Definition constant_on_attachment (Y : pType) (t : IsTrunc 7 Y) :
    [attachment -> Y, fun _ => point Y] <~>* Y.
  Proof.
    pose (on_sphere := @equiv_const_isconnected_inO (Tr 7) _ (Sphere@{Set} 8)
      (isconnected_sn 6) Y t).
    refine ((Build_pEquiv' on_sphere idpath : Y <~>* [Sphere@{Set} 8 -> Y, fun _ => point Y])^-1* o*E _).
    exact (Build_pEquiv' (bottom_restriction Y (@istrunc_leq 7 14 tt _ t)) idpath).
  Defined.
  Definition degree0 :
    GroupIsomorphism (integral_group 0 based_attachment) abgroup_Z :=
    grp_iso_compose (grp_iso_inverse (equiv_g_pi_n_em abgroup_Z 0))
      (groupiso_pi_functor 0 (constant_on_attachment K(abgroup_Z,1) _)).

  Definition positive_off (k : nat) (not8 : 8%nat = S k -> Empty)
    (not16 : 16%nat = S k -> Empty) : Contr (integral_group (S k) based_attachment).
  Proof.
    destruct k as [|k].
    - pose (e := groupiso_pi_functor 0 (constant_on_attachment K(abgroup_Z,2) _)).
      refine (@contr_equiv' _ _ (Build_Equiv _ _ (grp_iso_inverse e) _) _).
      exact (@isconnected_paths H 0 K(abgroup_Z,2) (isconnected_em (G:=abgroup_Z) 1) (point _) (point _)).
    - pose (hc := @isconnected_O_leq (Tr 2) (Tr (S (S k)))
        (@O_leq_Tr_leq (S (S k)) 2 tt) _ (isconnected_em (G:=abgroup_Z) (S (S k)))).
      pose (e := forget_basepoint_group (S (S k)) based_attachment hc).
      exact (@contr_equiv' _ _ (Build_Equiv _ _ e _) (all_off_degrees _ not8 not16)).
  Defined.
End OtherDegrees.

End SphericalAttachment.
