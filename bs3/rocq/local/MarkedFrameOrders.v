From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Spaces.Finite Require Import Fin Finite.
From HoTT.Spaces.Nat Require Import Core Division.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import CoverLoopCount FrameFundamentalGroup.
Require MarkedBaseConnectivity OrientedAxisLoops.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Open Scope nat_scope.
Local Unset Universe Minimization ToSet.
Definition interchange_mark {B:Type}(Y V:B->Type):
  {m:sig V & Y m.1} <~> {w:sig Y & V w.1}.
Proof. snapply equiv_adjointify.
 - intros [[t s] f]. exact ((t;f);s).
 - intros [[t f] s]. exact ((t;s);f).
 - intros [[t f] s]. reflexivity.
 - intros [[t s] f]. reflexivity.
Defined.
Module MarkedFrameOrders.
Module W:=FrameFundamentalGroup.FrameFundamentalGroup.W.
Module M:=W.M.
Module R:=W.R.
Module C:=MarkedBaseConnectivity.MarkedBaseConnectivity.
Module O:=OrientedAxisLoops.OrientedAxisLoops.
Local Opaque R.rotation_group W.sphere W.reflection.
Section Count.
Context `{Univalence} (V:R.base->Type) (n k:nat)(positive:(0<n)%nat)(product:(n*k)%nat=48)
 (sheets:forall T,merely(V T<~>Fin n))(conn:IsConnected (Tr 0) (sig V)).
Local Definition fin (w:W.octahedral_frames):Finite (V w.1):=Build_Finite _ n (sheets w.1).
Local Definition marked:={w:W.octahedral_frames & V w.1}.
Local Definition connected:IsConnected (Tr 0) marked :=
  @isconnected_equiv' (Tr 0) _ _ (interchange_mark W.frames_at V)
    (@isconnected_sigma (Tr 0) _ _ conn (fun m=>O.fiber_connected m.1)).
Definition order (z:marked):merely(Pi1 [marked,z] <~> Fin k).
Proof.
  destruct z as [w s].
  pose (base:=Build_Finite (Pi1 [W.octahedral_frames,w]) 48
    (FrameFundamentalGroup.FrameFundamentalGroup.fundamental_group_order w)).
  pose (N:=upstairs_finite (fun w:W.octahedral_frames=>V w.1) fin w s base).
  pose (counted:=order_of_cover (fun w:W.octahedral_frames=>V w.1) fin connected w s base).
  assert (count:@fcard _ N=k).
  { apply (isinj_nat_mul_l n positive). exact (counted^ @ product^). }
  exact (Trunc_functor (-1) (fun e=>equiv_path _ _ (ap Fin count) oE e)
    (@merely_equiv_fin _ N)).
Defined.
End Count.
Section Sizes.
Context `{Univalence}.
Local Definition axes3 (t:R.base):merely(R.axes t<~>Fin 3).
Proof. destruct t as [t p]. strip_truncations. destruct p. exact (tr R.axes_at_origin). Defined.
Local Definition two:Bool<~>Fin 2.
Proof. snapply equiv_adjointify.
 - intros [|];[exact (inr tt)|exact (inl (inr tt))].
 - intros [[[]|[]]|[]];[exact false|exact true].
 - intros [[[]|[]]|[]];reflexivity.
 - intros [];reflexivity.
Defined.
Local Definition fin_product (n m:nat):merely ((Fin n * Fin m)%type <~> Fin (n*m)) :=
  Trunc_functor (-1) (fun e=>equiv_path _ _ (ap Fin (fcard_prod (Fin n) (Fin m))) oE e)
    (merely_equiv_fin (Fin n * Fin m)%type).
Local Definition diag4 (t:R.base):merely(M.diagonals t<~>Fin 4).
Proof. destruct t as [t p]. strip_truncations. destruct p.
  refine (Trunc_functor (-1) (fun e=>e oE equiv_functor_prod' two two oE M.diagonals_at_origin) (fin_product 2 2)).
Defined.
Local Definition verts6 (t:R.base):merely(R.vertices t<~>Fin 6).
Proof. destruct t as [t p]. strip_truncations. destruct p.
  exact (Trunc_functor (-1) (fun e=>e oE equiv_functor_prod' (equiv_idmap (Fin 3)) two oE R.vertices_at_origin) (fin_product 3 2)).
Defined.
Local Definition flags12 (t:R.base):merely(C.both t<~>Fin 12).
Proof. pose proof (axes3 t) as a. pose proof (diag4 t) as d. strip_truncations.
  exact (Trunc_functor (-1) (fun e=>e oE equiv_functor_prod' a d) (fin_product 3 4)). Defined.
Definition axis_group_size := order R.axes 3 16 ltac:(repeat constructor) 1 axes3 C.axis_base_connected.
Definition diagonal_group_size := order M.diagonals 4 12 ltac:(repeat constructor) 1 diag4 C.diagonal_base_connected.
Definition flag_group_size := order C.both 12 4 ltac:(repeat constructor) 1 flags12 C.flag_base_connected.
Definition signed_axis_group_size := order R.vertices 6 8 ltac:(repeat constructor) 1 verts6 O.connected_marks.
End Sizes.
End MarkedFrameOrders.
