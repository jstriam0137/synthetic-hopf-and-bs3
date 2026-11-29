From HoTT Require Import Basics Types HFiber Colimits.Pushout Homotopy.Cofiber
  Homotopy.Join.Core Truncations.Core Truncations.Connectedness.

Local Open Scope path_scope.

(** One step of the projective-space construction.  At the cone point the
    new fiber is A.  Along the cone edge indexed by (b,x), the gluing
    equivalence is the chart centered at x. *)
Section ProjectiveStep.
  Context `{Univalence} {B A : Type} (P : B -> Type)
    (chart : forall b, P b -> P b <~> A).

  Local Definition projective_descent
    : poDescent (@pr1 B P) (const_tt (sig P)).
  Proof.
    snapply Build_poDescent.
    - exact P.
    - exact (fun _ => A).
    - exact (fun e => chart e.1 e.2).
  Defined.

  Definition projective_extension : Cofiber (@pr1 B P) -> Type
    := fam_podescent projective_descent.

  Definition projective_total_inclusion : sig P -> sig projective_extension
    := fun e => @exist _ projective_extension (cofib (@pr1 B P) e.1) e.2.

  Context (a0 : A) (diagonal : forall b x, chart b x x = a0).

  (** The edge indexed by (b,x) takes x to the distinguished point in the
      new fiber. Thus every total transition is nullhomotopic, even before
      determining the homotopy type of the new total space. *)
  Definition projective_total_null (e : sig P)
    : projective_total_inclusion e =
        @exist _ projective_extension (cf_apex (@pr1 B P)) a0.
  Proof.
    exact (flatten_pod_glue projective_descent e
      (pf := e.2) (pg := a0) (diagonal e.1 e.2)).
  Defined.

  Context `{IsConnected 0 A}.

  (** For fixed y, varying the chart center x gives an equivalence to A.
      Its fiber at a0 is equivalent to the based path space at y. *)
  Local Definition chart_centers (b : B) (y : P b)
    : IsEquiv (fun x => chart b x y).
  Proof.
    apply isequiv_contr_map.
    intro a.
    pose proof (merely_path_is0connected A a0 a) as p.
    strip_truncations.
    destruct p.
    exact (@contr_equiv _ _
          (equiv_functor_sigma_id (P := fun x => y = x)
          (fun x => equiv_concat_r (diagonal b x) _
                 oE equiv_ap' (chart b x) y x)) _ _).
  Defined.

  Local Definition swap_fiber_entries
    : {e : sig P & P e.1} <~> {e : sig P & P e.1}.
  Proof.
    refine (@equiv_adjointify {e : sig P & P e.1} {e : sig P & P e.1}
                             (fun z => ((z.1.1; z.2); z.1.2))
                             (fun z => ((z.1.1; z.2); z.1.2)) _ _);
      intros [[b x] y]; reflexivity.
  Defined.

  Local Definition projective_shear : {e : sig P & P e.1} <~> sig P * A
    := equiv_sigma_prod0 _ _
       oE equiv_functor_sigma_id (fun e =>
            Build_Equiv _ _ _ (chart_centers e.1 e.2))
       oE swap_fiber_entries.

  Definition projective_extension_total
    : sig projective_extension <~> Join (sig P) A.
  Proof.
    refine (_ oE equiv_pod_flatten projective_descent).
    refine (equiv_pushout projective_shear (equiv_idmap _)
      (equiv_contr_sigma (fun _ : Unit => A)) _ _).
    - intros [[b x] y]. reflexivity.
    - intros [[b x] y]. reflexivity.
  Defined.
End ProjectiveStep.
