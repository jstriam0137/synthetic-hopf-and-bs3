From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Spaces.Finite Require Import Finite Fin.
From HoTT.Spaces.Nat Require Import Core.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Algebra.Groups Require Import Group.
Require Import FrameFundamentalGroup.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Unset Universe Minimization ToSet.

(** In a connected finite covering, a loop in the base is classified by
    its lifted endpoint. Each endpoint has as many lifts as the fundamental
    group of the total space, even when no compatible choice of lifts exists. *)
Section SetImage.
Context `{Funext} {B S:Type} `{IsHSet S} (f:B->S)(y:S).
Local Definition read:=Trunc_rec f : Tr 0 B -> S.
Local Definition forward:Tr 0 (hfiber f y)->hfiber read y.
Proof. simple refine (Trunc_rec _). intros [b p]. exact (tr b;p). Defined.
Local Definition recover (b:Tr 0 B):read b=y -> Tr 0 (hfiber f y).
Proof. revert b. simple refine (Trunc_ind _ _). intros x p. exact (tr (x;p)). Defined.
Definition truncated_fiber : Tr 0 (hfiber f y) <~> hfiber read y.
Proof.
  refine (equiv_adjointify forward (fun w=>recover w.1 w.2) _ _).
  - intros [b p]. revert p. revert b. simple refine (Trunc_ind _ _).
    intros t h. reflexivity.
  - simple refine (Trunc_ind _ _). intros [b p]. reflexivity.
Defined.
End SetImage.
Section Cover.
Context `{Univalence} {B:Type}(F:B->Type)(finite:forall b,Finite(F b))
  (connected:IsConnected (Tr 0) (sig F))(b:B)(s:F b).
Local Existing Instance finite.
Local Instance mark_set:IsHSet (F b):=@hset_decpaths _ (decidablepaths_finite (F b) (H0:=finite b)).
Local Definition endpoint (p:b=b):F b:=transport F p s.
Local Definition loop_endpoint:Pi1 [B,b] -> F b:= @Trunc_rec 0 (b=b) (F b) mark_set endpoint.
Local Definition lift_at (t:F b):
  hfiber loop_endpoint t <~> Tr 0 ((b;s)=(b;t) :> sig F) :=
  equiv_O_functor (Tr 0) (equiv_path_sigma F (b;s) (b;t)) oE (truncated_fiber endpoint t)^-1.
Definition loops_split_over_cover : merely (Pi1 [B,b] <~> (F b * Pi1 [sig F,(b;s)])%type).
Proof.
  pose (X:=[sig F,(b;s)]).
  assert (fiber:forall t:F b, merely (hfiber loop_endpoint t <~> Pi1 X)).
  { intro t. pose proof (@merely_path_is0connected _ _ connected (b;s) (b;t)) as p.
    refine (Trunc_functor (-1) (fun q=>_ oE lift_at t) p).
    exact (equiv_O_functor (Tr 0) (equiv_concat_r q^ (b;s))). }
  pose proof (finite_joint_choice (finite b) _ fiber) as charts. strip_truncations.
  exact (tr (equiv_sigma_prod0 _ _ oE equiv_functor_sigma_id charts oE
    equiv_fibration_replacement loop_endpoint)).
Defined.
Context (down:Finite (Pi1 [B,b])).
Definition upstairs_finite:Finite (Pi1 [sig F,(b;s)]) :=
  finite_equiv' _ (lift_at s) (@finite_hfiber _ _ loop_endpoint s down (finite b)).
Definition order_of_cover :
  @fcard _ down = (@fcard _ (finite b) * @fcard _ upstairs_finite)%nat.
Proof.
  pose proof loops_split_over_cover as e. strip_truncations.
  refine (@fcard_equiv' _ _ e down (@finite_prod _ _ (finite b) upstairs_finite) @ _).
  exact (@fcard_prod _ _ (finite b) upstairs_finite).
Defined.
End Cover.
