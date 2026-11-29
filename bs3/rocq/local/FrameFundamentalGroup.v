From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Spaces Require Import Spheres BAut.Bool.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces.Finite Require Import Fin Finite.
From HoTT.Spaces.Nat Require Import Core.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Algebra.Groups Require Import Group.
Require Import TorsorCoordinates SpinAxis HopfSpinLift MarkedDimension.
Require RotationSpin OctahedralFrames.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Unset Universe Minimization ToSet.

Definition sign_paths_two `{Univalence} (a b : BAut Bool) : merely ((a=b) <~> Bool).
Proof. baut_reduce. apply tr. exact ((equiv_equiv_inhab_baut_bool_bool true (point (BAut Bool)))^-1
  oE (path_baut (point (BAut Bool)) (point (BAut Bool)))^-1). Defined.
Definition finite_joint_choice `{Univalence} {X : Type} (fin : Finite X) (P : X -> Type)
  (w : forall x, merely (P x)) : merely (forall x, P x) :=
  @center _ (@finite_sections_connected _ X fin (-1) P (fun x => contr_inhabited_hprop (merely (P x)) (w x))).

(** Loops of the spin base are a two-element fiber over each of the
    24 rotations. This counts the extension without choosing lifts
    compatible with multiplication. *)
Section Extension.
Context `{Univalence} {B G : Type} (P : B -> Type) (kernel : forall b, merely (P b <~> BAut Bool))
  (b:B) (x:P b) (fin : Finite G) (loops : merely ((b=b)<~>G)).
Definition extension_loops_set : merely (((b;x)=(b;x) :> sig P) <~> (G*Bool)%type).
Proof.
  pose proof (kernel b) as k. strip_truncations.
  pose (D := fun p : b=b => transport P p x = x).
  assert (s : forall p, merely (D p <~> Bool)).
  { intro p. refine (Trunc_functor (-1) (fun e => e oE equiv_ap k (transport P p x) x) _).
    exact (sign_paths_two _ _). }
  pose proof (finite_joint_choice (finite_equiv' _ loops^-1%equiv fin) _ s) as charts. strip_truncations.
  apply tr. refine (equiv_functor_prod' loops (equiv_idmap Bool) oE equiv_sigma_prod0 _ _ oE _).
  exact (equiv_functor_sigma_id charts oE (equiv_path_sigma P (b;x) (b;x))^-1).
Defined.
End Extension.

Section Bundles.
Context `{Univalence} {B : Type} (P:B->Type) (c:forall b, IsConnected (Tr 1) (P b))
  (t:IsTrunc 1 B) (s:sig P).
Definition pi_of_sphere_bundle : Pi1 [sig P,s] <~> (s.1=s.1).
Proof.
  pose (f := @Build_pMap [sig P,s] [B,s.1] (@pr1 B P) idpath).
  assert (cn : IsConnMap (Tr 1) f).
  { intro b. exact (@isconnected_equiv' (Tr 1) _ _ (hfiber_fibration b P) (c b)). }
  refine ((equiv_tr 0 (s.1=s.1))^-1 oE _).
  exact (equiv_groupisomorphism (@grp_iso_pi_connmap _ 0 [sig P,s] [B,s.1] f cn)).
Defined.
End Bundles.

Definition spin_kernel_truncated `{Univalence} (Y:Type) (m:merely (Y <~> BAut Bool)) : IsTrunc 1 Y.
Proof.
  simple refine (Trunc_rec _ m). intro e. exact (istrunc_equiv_istrunc _ e^-1).
Defined.

Module FrameFundamentalGroup.
Module S := RotationSpin.RotationSpin.
Module W := OctahedralFrames.OctahedralFrames.
Module R := W.R.
Local Opaque R.rotation_group S.degree W.sphere W.reflection.
Section Frames.
Context `{Univalence}.
Local Definition lifts (T : R.base) := spin_lifts (W.sphere T) (W.reflection T) (S.degree T).
Local Definition base := sig lifts.
Local Definition fiber (b:base) := spin_hopf_family W.sphere (fun T => W.reflection T) S.degree b.
Local Definition frames : sig fiber <~> W.octahedral_frames :=
  spin_total_axis_frames W.sphere (fun T => W.reflection T) S.degree S.charts (fun T => S.norm T (S.degree T)).
Local Definition truncated_base : IsTrunc 1 base :=
  @istrunc_sigma R.base lifts 1 (torsors_one_type R.rotation_group)
    (fun T=>spin_kernel_truncated (lifts T) (S.kernel T)).
Local Definition fiber_connected (b:base) : IsConnected (Tr 1) (fiber b).
Proof.
  pose proof (spin_hopf_sphere_fibers W.sphere (fun T => W.reflection T) S.degree S.charts b) as e.
  strip_truncations. exact (@isconnected_equiv' (Tr 1) _ _ e^-1%equiv (isconnected_pred 1 _ (H:=isconnected_sn 1))).
Defined.
Local Definition sphere_pi (s:sig fiber) : Pi1 [sig fiber,s] <~> (s.1=s.1) :=
  @pi_of_sphere_bundle _ base fiber fiber_connected truncated_base s.
Local Instance rotations_finite : Finite R.rotation := finite_prod _ _.
Local Definition rotation_loops (b : R.base) : merely ((b=b)<~>R.rotation).
Proof. destruct b as [b p]. strip_truncations. destruct p. exact (tr (torsor_loops R.rotation_group)). Defined.
Definition frame_pi_cardinality (w : W.octahedral_frames) :
  merely (Pi1 [W.octahedral_frames,w] <~> (R.rotation*Bool)%type).
Proof.
  revert w. simple refine (equiv_ind frames _ _). intro s.
  pose (move := @Build_pEquiv' [sig fiber,s] [W.octahedral_frames,frames s] frames idpath).
  refine (Trunc_functor (-1) (fun e => e oE sphere_pi s
    oE (equiv_groupisomorphism (groupiso_pi_functor 0 move))^-1) _).
  exact (extension_loops_set lifts S.kernel s.1.1 s.1.2 rotations_finite (rotation_loops s.1.1)).
Defined.
Local Definition bool_finite : Finite Bool.
Proof.
  refine (Build_Finite Bool 2 (tr _)). snapply equiv_adjointify.
  - intros [|]; [exact (inr tt)|exact (inl (inr tt))].
  - intros [[[]|[]]|[]]; [exact false|exact true].
  - intros [[[]|[]]|[]]; reflexivity.
  - intros []; reflexivity.
Defined.
Local Existing Instance bool_finite.
Definition fundamental_group_order (w:W.octahedral_frames) : merely (Pi1 [W.octahedral_frames,w] <~> Fin 48).
Proof.
  pose proof (frame_pi_cardinality w) as parts. strip_truncations.
  pose proof (merely_equiv_fin (R.rotation*Bool)%type) as num. strip_truncations.
  apply tr. refine (equiv_path _ _ (ap Fin _) oE num oE parts).
  refine (fcard_prod R.rotation Bool @ _). exact (ap (fun n=>(n*2)%nat) R.rotation_order).
Defined.
End Frames.
End FrameFundamentalGroup.
