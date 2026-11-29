Unset Allow StrictProp.
(** C: the Hopf endpoint, uniformly in the sphere dimension.

    This file assembles a connected sphere H-space into the full fibration
    record.  It is the common final step; it does not claim to construct
    the input H-space from finite carrier data.  In particular the generic
    endpoint must not be confused with the still separate grid backends. *)
From HoTT Require Import Basics Types Pointed HFiber Truncations.
From HoTT Require Import Homotopy.Hopf Homotopy.HSpace Homotopy.Suspension
  Homotopy.Join.JoinSusp Spaces.Spheres Spaces.Nat.Core.

Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope trunc_scope.

(** For an n-sphere fiber this is the (2n+1)-sphere.  Writing the index
    with truncation predecessor matches the library join theorem without
    inserting transport in either the projection or its computation law. *)
Definition hopf_total_dimension (n : nat) : trunc_index
  := ((S n + S n)%nat).-1.

Record SphericalHopfData (n : nat) := {
  spherical_product : IsHSpace (psphere n);
  spherical_family : Sphere (S n) -> Type;
  spherical_north_chart : Sphere n <~> spherical_family North;
  spherical_south_chart : Sphere n <~> spherical_family South;
  spherical_meridian : forall x y : Sphere n,
    transport spherical_family (merid x) (spherical_north_chart y) =
      spherical_south_chart (@hspace_op (psphere n) spherical_product x y);
  spherical_total : { z : Sphere (S n) & spherical_family z }
    <~> Sphere (hopf_total_dimension n);
  spherical_projection : Sphere (hopf_total_dimension n) -> Sphere (S n);
  spherical_projection_total : forall u,
    spherical_projection (spherical_total u) = u.1;
  spherical_fiber_chart : forall z,
    hfiber spherical_projection z <~> spherical_family z;
  spherical_fibers_merely : forall z,
    merely (hfiber spherical_projection z <~> Sphere n)
}.

Arguments spherical_product {n} _.
Arguments spherical_family {n} _ _.
Arguments spherical_north_chart {n} _.
Arguments spherical_south_chart {n} _.
Arguments spherical_meridian {n} _ _ _.
Arguments spherical_total {n} _.
Arguments spherical_projection {n} _ _.
Arguments spherical_projection_total {n} _ _.
Arguments spherical_fiber_chart {n} _ _.
Arguments spherical_fibers_merely {n} _ _.

Section Assembly.
  Context `{Univalence} (n : nat) (M : IsHSpace (psphere n))
    (connected : IsConnected 0 (psphere n)).
  Local Existing Instance M.
  Local Existing Instance connected.

  Definition connected_sphere_hopf_family : pFam (psphere (S n))
    := hopf_construction (psphere n).

  Definition connected_sphere_hopf_meridian (x y : Sphere n) :
    transport connected_sphere_hopf_family (merid x) y = x * y
    := transport_hopf_construction x y.

  Definition connected_sphere_hopf_total :
    { z : Sphere (S n) & connected_sphere_hopf_family z }
      <~> Sphere (hopf_total_dimension n)
    := equiv_join_sphere (S n) (S n) oE
         pointed_equiv_equiv (pequiv_hopf_total_join (psphere n)).

  Definition connected_sphere_hopf_projection :
    Sphere (hopf_total_dimension n) -> Sphere (S n)
    := pr1 o connected_sphere_hopf_total^-1.

  Definition connected_sphere_hopf_fiber (z : Sphere (S n)) :
    hfiber connected_sphere_hopf_projection z <~> connected_sphere_hopf_family z.
  Proof.
    refine ((hfiber_fibration z connected_sphere_hopf_family)^-1 oE _).
    exact (equiv_functor_hfiber (f := connected_sphere_hopf_projection) (g := pr1)
      (h := connected_sphere_hopf_total^-1%equiv) (k := equiv_idmap _)
      (fun _ => idpath) z).
  Defined.

  Definition connected_sphere_hopf_fiber_north :
    hfiber connected_sphere_hopf_projection North <~> Sphere n
    := connected_sphere_hopf_fiber North.

  Definition connected_sphere_hopf_fiber_south :
    hfiber connected_sphere_hopf_projection South <~> Sphere n
    := connected_sphere_hopf_fiber South.

  Definition connected_sphere_hopf_fibers_merely (z : Sphere (S n)) :
    merely (hfiber connected_sphere_hopf_projection z <~> Sphere n).
  Proof.
    refine (Susp_ind
      (fun t => merely (hfiber connected_sphere_hopf_projection t <~> Sphere n))
      (tr connected_sphere_hopf_fiber_north) (tr connected_sphere_hopf_fiber_south) _ z).
    intro x. apply path_ishprop.
  Defined.

  Definition spherical_hopf_from_hspace : SphericalHopfData n.
  Proof.
    refine {| spherical_product := M;
      spherical_family := connected_sphere_hopf_family;
      spherical_north_chart := equiv_idmap _;
      spherical_south_chart := equiv_idmap _;
      spherical_meridian := connected_sphere_hopf_meridian;
      spherical_total := connected_sphere_hopf_total;
      spherical_projection := connected_sphere_hopf_projection;
      spherical_fiber_chart := connected_sphere_hopf_fiber;
      spherical_fibers_merely := connected_sphere_hopf_fibers_merely |}.
    intro u. exact (ap pr1 (eissect connected_sphere_hopf_total u)).
  Defined.

  (** The exported H-space and its multiplication are exactly the inputs. *)
  Definition connected_sphere_hopf_product_readback :
    spherical_product spherical_hopf_from_hspace = M := idpath.
  Definition connected_sphere_hopf_multiplication_readback :
    @hspace_op (psphere n)
      (spherical_product spherical_hopf_from_hspace) =
    @hspace_op (psphere n) M := idpath.
End Assembly.

(** Connectivity is proved once for every positive sphere dimension. *)
Definition positive_sphere_connected (k : nat) :
  IsConnected 0 (psphere (S k)).
Proof.
  induction k as [|k IH].
  - exact (isconnected_sn (-1)).
  - exact (@isconnected_pred 0 _ (@isconnected_susp 0 (Sphere (S k)) IH)).
Defined.

Definition positive_sphere_hopf `{Univalence} (k : nat)
  (M : IsHSpace (psphere (S k))) : SphericalHopfData (S k)
  := spherical_hopf_from_hspace (S k) M (positive_sphere_connected k).
