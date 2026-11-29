From HoTT Require Import Basics Types HSet Truncations HFiber Pointed.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require Import CoverLoopCount FrameFundamentalGroup.
Require SecondClassKernel.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Section Fiber.
Context `{Univalence} {B:Type}(F:B->Type)(b:B)(s:F b)(setloops:IsHSet (b=b)).
Let v:=(b;s):sig F.
Local Existing Instance setloops.
Let ev:Pi1 [sig F,v]->(b=b):=Trunc_rec (@ap _ _ (@pr1 B F) v v).
Definition lifted_loop_at (p:b=b):hfiber ev p <~> Tr 0 (transport F p s=s) :=
 equiv_O_functor (Tr 0) (SecondClassKernel.SecondClassKernel.path_lifts F s s p)^-1%equiv
 oE (truncated_fiber (@ap _ _ (@pr1 B F) v v) p)^-1.
Definition loop_fiber_at_unit: hfiber ev (idpath b) <~> Pi1 [F b,s]:=lifted_loop_at (idpath b).
Context (c:IsConnected (Tr 0) (F b))(fin:Finite (b=b)).
Definition based_sigma_loops:merely (Pi1 [sig F,v] <~> ((b=b)*Pi1 [F b,s])%type).
Proof.
 assert (same:forall p:b=b,merely (hfiber ev p <~> Pi1 [F b,s])).
 { intro p. refine (Trunc_functor (-1) _ (@merely_path_is0connected _ (F b) c (transport F p s) s)).
   intro q. exact (equiv_O_functor (Tr 0) (equiv_concat_l q^ s) oE lifted_loop_at p). }
 pose proof (finite_joint_choice fin _ same) as j. strip_truncations.
 exact (tr (equiv_sigma_prod0 _ _ oE equiv_functor_sigma_id j oE equiv_fibration_replacement ev)).
Defined.
End Fiber.
