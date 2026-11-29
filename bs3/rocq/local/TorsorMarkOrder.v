From HoTT Require Import Basics Types HSet Truncations Pointed HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Spaces.Finite Require Import Fin Finite.
From HoTT.Spaces.Nat Require Import Core Division.
Require Import CoverLoopCount TorsorCoordinates.
Local Open Scope pointed_scope.
Local Open Scope nat_scope.
Local Open Scope path_scope.
Section Marks.
Context `{Univalence}(G:Group)(size n m:nat)(nonzero:(0<n)%nat)(product:(n*m)%nat=size)
 (rotations:merely(G<~>Fin size)).
Local Notation B:=(group_torsors G).
Context (V:B->Type)(sheets:forall t,merely(V t<~>Fin n))(conn:IsConnected (Tr 0) (sig V)).
Local Definition fs (t:B):Finite (V t):=Build_Finite _ n (sheets t).
Local Definition pi_size (t:B):merely(Pi1 [B,t]<~>Fin size).
Proof.
 destruct t as [t p]. strip_truncations. destruct p.
 apply tr. refine (rotations oE torsor_loops G oE _).
 exact (@equiv_tr 0 _ (@istrunc_paths B 0 (torsors_one_type G) _ _))^-1%equiv.
Defined.
Definition mark_loop_count (x:sig V):merely ((x=x) <~> Fin m).
Proof.
 destruct x as [t v].
 pose (down:=Build_Finite (Pi1 [B,t]) size (pi_size t)).
 pose (up:=upstairs_finite V fs t v down).
 pose (count:=order_of_cover V fs conn t v down).
 assert (eq:@fcard _ up=m). { apply (isinj_nat_mul_l n nonzero). exact (count^ @ product^). }
 assert (truncated:IsTrunc 1 (sig V)).
 { refine (@istrunc_sigma B V 1 (torsors_one_type G) _). intro a.
   exact (@istrunc_succ 0 _ (@hset_decpaths _ (@decidablepaths_finite _ (V a) (fs a)))). }
 pose (p:=@equiv_tr 0 ((t;v)=(t;v):>sig V) (@istrunc_paths (sig V) 0 truncated _ _)).
 exact (Trunc_functor (-1) (fun e=>equiv_path _ _ (ap Fin eq) oE e oE p) (@merely_equiv_fin _ up)).
Defined.
End Marks.
