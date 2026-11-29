(** Circle actions on the parameter of the BR join square. These equations
    track both the normalized diamond and the two functions applied to it. *)
From HoTT Require Import Basics Types Pointed Truncations Homotopy.Suspension
  Homotopy.HSpace.Core Homotopy.HSpaceS1 Homotopy.CayleyDickson
  Spaces.Spheres Classes.interfaces.abstract_algebra.
From Octonionic Require Import QuaternionicImaginaroid BRDiamond.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Section Words.
  Context {C : Type} (m : C -> C -> C) (j n : C -> C) (e : C).
  Local Infix "**" := m (at level 30, right associativity).
  Context (assoc : forall a b c, a ** (b ** c) = (a ** b) ** c)
    (comm : forall a b, a ** b = b ** a)
    (unit_l : forall a, e ** a = a)
    (inv_l : forall a, j a ** a = e)
    (rev : forall a b, j (a ** b) = j b ** j a)
    (inv_inv : forall a, j (j a) = a).

  Local Definition swap_first (a b c:C) : a ** (b ** c) = b ** (a ** c)
    := assoc _ _ _ @ ap (fun x => x ** c) (comm a b) @ (assoc _ _ _)^.
  (** Move a given atom to the head of a nonempty right-associated word. *)
  Local Ltac extract_atom a w :=
    lazymatch w with
    | m a ?v => constr:(idpath (a ** v))
    | m ?b a => constr:(comm b a)
    | m ?b ?v =>
      let h := extract_atom a v in
      let t := type of h in lazymatch t with
      | _ = m _ ?z => constr:(ap (m b) h @ swap_first b a z)
      end
    end.
  Local Ltac reorder :=
    first [ reflexivity |
      lazymatch goal with
      | |- ?w = m ?a ?rest =>
        let h := extract_atom a w in
        refine (h @ _); apply (ap (m a)); reorder
      end ].
  Local Ltac order_words := repeat rewrite <- assoc; reorder.

  Definition diamond_phase a b c d := ((j c ** j a) ** d) ** j b.
  Definition diamond_first a c t := a ** (c ** n t).
  Definition diamond_second b c t := c ** (t ** b).

  Definition phase_left u a b c d :
    diamond_phase (u ** a) (j u ** b) c d = diamond_phase a b c d.
  Proof.
    unfold diamond_phase. rewrite !rev, inv_inv.
    transitivity ((j u ** u) ** (((j c ** j a) ** d) ** j b)).
    - order_words.
    - rewrite inv_l. apply unit_l.
  Defined.

  Definition phase_right v a b c d :
    diamond_phase a b (c ** v) (v ** d) = diamond_phase a b c d.
  Proof.
    unfold diamond_phase. rewrite rev.
    transitivity ((j v ** v) ** (((j c ** j a) ** d) ** j b)).
    - order_words.
    - rewrite inv_l. apply unit_l.
  Defined.

  Definition phase_balance v a b c d :
    diamond_phase (a ** v) (v ** b) c d =
    diamond_phase a b (v ** c) (j v ** d).
  Proof. unfold diamond_phase. rewrite !rev. order_words. Defined.

  Definition first_left u a c t :
    diamond_first (u ** a) c t = u ** diamond_first a c t.
  Proof. unfold diamond_first. order_words. Defined.
  Definition second_left u b c t :
    diamond_second (j u ** b) c t = j u ** diamond_second b c t.
  Proof. unfold diamond_second. order_words. Defined.
  Definition first_right v a c t :
    diamond_first a (c ** v) t = diamond_first a c t ** v.
  Proof. unfold diamond_first. order_words. Defined.
  Definition second_right v b c t :
    diamond_second b (c ** v) t = v ** diamond_second b c t.
  Proof. unfold diamond_second. order_words. Defined.
  Definition first_balance v a c t :
    diamond_first (a ** v) c t = diamond_first a (v ** c) t.
  Proof. unfold diamond_first. order_words. Defined.
  Definition second_balance v b c t :
    diamond_second (v ** b) c t = diamond_second b (v ** c) t.
  Proof. unfold diamond_second. order_words. Defined.
End Words.

Section ActualPhases.
  Context `{Univalence}.
  Local Existing Instance circle_imaginaroid.
  Local Notation C := (psphere 1).
  Local Notation cj := (conjugate_susp (Sphere 0) (susp_neg Empty)).
  Local Notation cm := sgop_s1.
  Local Notation rev := (@cdi_susp_conjug_distr _ circle_imaginaroid).
  Local Notation inv_l := (@cdi_susp_conjug_left_inv _ circle_imaginaroid).
  Local Notation inv_inv := (@involutive_conjugate_susp (Sphere 0)
                               (susp_neg Empty) (susp_neg_inv Empty)).
  Definition br_phase_left (u a b c d : C)
    : phase_parameter circle_imaginaroid (cm u a) (cm (cj u) b) c d =
      phase_parameter circle_imaginaroid a b c d
    := phase_left cm cj North associative_sgop_s1 commutative_sgop_s1
         leftidentity_s1 inv_l rev inv_inv u a b c d.
  Definition br_phase_right (v a b c d : C)
    : phase_parameter circle_imaginaroid a b (cm c v) (cm v d) =
      phase_parameter circle_imaginaroid a b c d
    := phase_right cm cj North associative_sgop_s1 commutative_sgop_s1
         leftidentity_s1 inv_l rev v a b c d.
  Definition br_phase_balance (v a b c d : C)
    : phase_parameter circle_imaginaroid (cm a v) (cm v b) c d =
      phase_parameter circle_imaginaroid a b (cm v c) (cm (cj v) d)
    := phase_balance cm cj associative_sgop_s1 commutative_sgop_s1 rev v a b c d.
End ActualPhases.

(** A winding choice matters for paths between circle words. Any free
    homotopy can be adjusted to a prescribed path at the phase origin.
    The resulting family is unique at every phase. *)
Section Normalization.
  Local Open Scope trunc_scope.
  Context `{Univalence}.
  Local Notation C := (Sphere 1).
  Local Instance circ_conn : IsConnected 0 (psphere 1) := isconnected_sn (-1).
  Local Definition right_translation (v:C) : C <~> C :=
    Build_Equiv _ _ (fun t => sgop_s1 t v)
      (@isequiv_hspace_right_op _ (psphere 1) hspace_s1 circ_conn v).

  Definition propagate_loop (v:C) (l:v=v) (z:C) : z=z :=
    ap (fun t => sgop_s1 t z) ((equiv_ap (right_translation v) North North)^-1 l).

  Definition propagate_loop_at (v:C) (l:v=v) : propagate_loop v l v = l :=
    eisretr (equiv_ap (right_translation v) North North) l.

  Definition normalized_phase_homotopy {A : Type} (a0:A) {f g:A->C}
    (h:f==g) (at0:f a0=g a0) : f==g :=
    fun a => h a @ propagate_loop (g a0) ((h a0)^ @ at0) (g a).

  Definition normalized_phase_homotopy_at {A : Type} (a0:A) {f g:A->C}
    (h:f==g) (at0:f a0=g a0) : normalized_phase_homotopy a0 h at0 a0 = at0.
  Proof. unfold normalized_phase_homotopy. rewrite propagate_loop_at. apply concat_p_Vp. Defined.

  Definition phase_homotopy_ext {f g:C->C} (h k:f==g) (at0:h North=k North)
    : forall u, h u=k u.
  Proof.
    refine (Sph1_ind (fun u => h u = k u) at0 _).
    apply path_ishprop.
  Defined.

  Definition left_phase_normalized (a b c d:C) :=
    normalized_phase_homotopy North (fun u => br_phase_left u a b c d) idpath.
  Definition left_phase_at_unit (a b c d:C)
    : left_phase_normalized a b c d North = idpath :=
    normalized_phase_homotopy_at North (fun u => br_phase_left u a b c d) idpath.
End Normalization.
