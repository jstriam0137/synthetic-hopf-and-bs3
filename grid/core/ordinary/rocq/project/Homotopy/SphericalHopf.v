Unset Allow StrictProp.
(** Uniform Hopf assembly including disconnected sphere zero. *)
From HoTT Require Import Basics Types Pointed HFiber Truncations.
From HoTT Require Import Homotopy.Hopf Homotopy.HSpace Homotopy.Suspension
  Homotopy.Join.JoinSusp Spaces.Spheres Spaces.Nat.Core.

Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope trunc_scope.

From SyntheticHopf Require Import Homotopy.SphericalHopfData.
Section Assembly.
  Context `{Univalence} (n : nat) (M : IsHSpace (psphere n))
    (leftTranslations : forall a, IsEquiv (@hspace_op (psphere n) M a))
    (rightTranslations : forall a, IsEquiv (fun x => @hspace_op (psphere n) M x a)).
  Local Existing Instance M.
  Local Existing Instance leftTranslations.
  Local Existing Instance rightTranslations.

  Definition sphere_hopf_family : pFam (psphere (S n))
    := hopf_construction (psphere n).

  Definition sphere_hopf_meridian (x y : Sphere n) :
    transport sphere_hopf_family (merid x) y = x * y
    := transport_hopf_construction x y.

  Definition sphere_hopf_total :
    { z : Sphere (S n) & sphere_hopf_family z }
      <~> Sphere (hopf_total_dimension n)
    := equiv_join_sphere (S n) (S n) oE
         pointed_equiv_equiv (pequiv_hopf_total_join (psphere n)).

  Definition sphere_hopf_projection :
    Sphere (hopf_total_dimension n) -> Sphere (S n)
    := pr1 o sphere_hopf_total^-1.

  Definition sphere_hopf_fiber (z : Sphere (S n)) :
    hfiber sphere_hopf_projection z <~> sphere_hopf_family z.
  Proof.
    refine ((hfiber_fibration z sphere_hopf_family)^-1 oE _).
    exact (equiv_functor_hfiber (f := sphere_hopf_projection) (g := pr1)
      (h := sphere_hopf_total^-1%equiv) (k := equiv_idmap _)
      (fun _ => idpath) z).
  Defined.

  Definition sphere_hopf_fiber_north :
    hfiber sphere_hopf_projection North <~> Sphere n
    := sphere_hopf_fiber North.

  Definition sphere_hopf_fiber_south :
    hfiber sphere_hopf_projection South <~> Sphere n
    := sphere_hopf_fiber South.

  Definition sphere_hopf_fibers_merely (z : Sphere (S n)) :
    merely (hfiber sphere_hopf_projection z <~> Sphere n).
  Proof.
    refine (Susp_ind
      (fun t => merely (hfiber sphere_hopf_projection t <~> Sphere n))
      (tr sphere_hopf_fiber_north) (tr sphere_hopf_fiber_south) _ z).
    intro x. apply path_ishprop.
  Defined.

  Definition spherical_hopf_from_translations : SphericalHopfData n.
  Proof.
    refine {| spherical_product := M;
      spherical_family := sphere_hopf_family;
      spherical_north_chart := equiv_idmap _;
      spherical_south_chart := equiv_idmap _;
      spherical_meridian := sphere_hopf_meridian;
      spherical_total := sphere_hopf_total;
      spherical_projection := sphere_hopf_projection;
      spherical_fiber_chart := sphere_hopf_fiber;
      spherical_fibers_merely := sphere_hopf_fibers_merely |}.
    intro u. exact (ap pr1 (eissect sphere_hopf_total u)).
  Defined.

  (** The exported H-space and its multiplication are exactly the inputs. *)
  Definition sphere_hopf_product_readback :
    spherical_product spherical_hopf_from_translations = M := idpath.
  Definition sphere_hopf_multiplication_readback :
    @hspace_op (psphere n)
      (spherical_product spherical_hopf_from_translations) =
    @hspace_op (psphere n) M := idpath.
End Assembly.

