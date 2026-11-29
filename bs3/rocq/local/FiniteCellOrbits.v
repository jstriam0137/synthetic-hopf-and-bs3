From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Colimits Require Import Quotient.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagDimension MarkedDimension OrbitDimension.
Local Open Scope path_scope.

(** Over a connected finite-group classifier a finite orbit with trivial
    stabilizers is an ordinary finite set. The proof takes a detachable
    quotient of the fiber at the origin, without enumerating all torsors. *)
Section FiniteImage.
Context `{Univalence} {A B : Type} `{Finite A, IsHSet B} (f : A -> B)
  (onto : forall b, merely (hfiber f b)) (test : forall x y, Decidable (f x = f y)).
Local Definition rel (x y : A) := f x = f y.
Local Instance rel_refl : Reflexive rel := fun _ => 1.
Local Instance rel_symm : Symmetric rel := fun _ _ => inverse.
Local Instance rel_trans : Transitive rel := fun _ _ _ => concat.
Local Instance rel_prop : is_mere_relation _ rel := fun _ _ => _.
Local Definition induced := Quotient_rec rel B f (fun _ _ => idmap).
Local Definition lift_equal : forall x y, induced x = induced y -> x=y.
Proof.
  snapply (Quotient_ind2_hprop rel).
  - intros x y. exact _.
  - intros x y h. apply qglue. exact h.
Defined.
Definition finite_surjective_image : Finite B.
Proof.
  unshelve refine (@finite_equiv (Quotient rel) B induced _ (@finite_quotient _ A _ rel _ rel_refl rel_trans rel_symm test)).
  apply isequiv_surj_emb.
  - intro b. refine (contr_inhabited_hprop (merely (hfiber induced b)) _). refine (Trunc_functor (-1) _ (onto b)).
    intros [a p]. exact (class_of rel a;p).
  - intro b. apply hprop_allpath. intros [x p] [y q]. apply path_sigma_hprop.
    exact (lift_equal x y (p@q^)).
Defined.
End FiniteImage.

Section Orbits.
Context `{Univalence} {B : Type} (b : B) (conn : IsConnected (Tr 0) B)
  (loops_finite : Finite (b=b)) (P : B -> Type) (fiber_finite : Finite (P b)).
Local Instance fibers_finite (x : B) : Finite (P x).
Proof. pose proof (@merely_path_is0connected _ B conn b x) as e. strip_truncations. destruct e. exact fiber_finite. Defined.
Local Definition path_signatures (v w : P b) := {q : b=b & transport P q v=w}.
Local Instance paths_finite (v w : P b) : Finite ((b;v)=(b;w) :> sig P).
Proof.
  apply (finite_equiv' _ (equiv_path_sigma P (b;v) (b;w))).
  apply (@finite_sigma (b=b) _ loops_finite). intro q. exact _.
Defined.
Local Instance base_one_type : IsTrunc 1 B.
Proof.
  apply istrunc_S. intros u v.
  pose proof (@merely_path_is0connected _ B conn b u) as e.
  pose proof (@merely_path_is0connected _ B conn b v) as d.
  strip_truncations. destruct e,d. exact (@hset_decpaths _ (decidablepaths_finite _ (H0:=loops_finite))).
Defined.
Local Instance total_one_type : IsTrunc 1 (sig P) := _.
Context (free : forall (v : P b) (q : b=b), transport P q v = v -> q=1).
Local Instance orbit_set : IsHSet (sig P).
Proof.
  refine (@hset_axiomK (sig P) _). intros [t v] p.
  pose proof (@merely_path_is0connected _ B conn b t) as e. revert v p. strip_truncations. destruct e.
  intros v p. pose (z := (equiv_path_sigma P (b;v) (b;v))^-1 p).
  apply (equiv_inj (equiv_path_sigma P (b;v) (b;v))^-1%equiv), path_sigma_hprop.
  exact (free v z.1 z.2).
Defined.
Definition free_orbit_finite : Finite (sig P).
Proof.
  apply (finite_surjective_image (@exist _ P b)).
  - intros [t v]. pose proof (@merely_path_is0connected _ B conn b t) as e.
    revert v. strip_truncations. destruct e. intro v. exact (tr (v;1)).
  - intros x y. exact (@decidable_finite_hprop _ _ (paths_finite x y)).
Defined.
End Orbits.
