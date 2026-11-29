From HoTT Require Import Basics Types HSet Truncations Pointed HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Spaces.Finite Require Import Fin Finite.
From HoTT.Spaces.Nat Require Import Core.
Require Import FiberLoopCount MarkedFrameOrders.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Section Mark.
Context `{Univalence}{B:Type}(Y V:B->Type)(b:B)(v:V b)(y:Y b).
Let m0:=(b;v):sig V.
Let y0:=(b;y):sig Y.
Let over:={w:sig Y & V w.1}.
Let at_mark:=(y0;v):over.
Context (n k:nat)(marks:merely((m0=m0)<~>Fin n))(fib:merely(Pi1 [Y b,y]<~>Fin k))
 (cy:IsConnected (Tr 0) (Y b)).
Definition count_marked_fibers:merely (Pi1 [over,at_mark] <~> Fin (n*k)%nat).
Proof.
 pose (finite:=Build_Finite _ n marks).
 pose (hset:=@hset_decpaths _ (@decidablepaths_finite _ _ finite)).
 pose proof (based_sigma_loops (fun m:sig V=>Y m.1) m0 y hset cy finite) as raw.
 pose proof (MarkedFrameOrders.MarkedFrameOrders.fin_product n k) as mul. pose proof marks as mb.
 strip_truncations.
 pose (w:=(m0;y):{m:sig V & Y m.1}).
 pose (e:=equiv_O_functor (Tr 0) (equiv_ap (interchange_mark Y V) w w)).
 exact (tr (mul oE equiv_functor_prod' mb fib oE raw oE e^-1)).
Defined.
End Mark.
