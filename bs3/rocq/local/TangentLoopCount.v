From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Spaces Require Import Spheres BAut.Bool.
From HoTT.Universes Require Import BAut.
Require Import SpinAxis HopfSpinLift FrameFundamentalGroup.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Section OneFiber.
Context `{Univalence} (V:Type)(a:V->V)(d:Tr 0 (V->spin_coeff))
  (charts:merely {e:V<~>Sphere 2 & d=tr (tr o e)})
  (det:Trunc_functor 0 (spin_norm a) d=tr (fun _=>point HopfSpinLift.spin_loops)).
Let lifts:=spin_lifts V a d.
Let F (s:lifts):=hfiber s.1.1 (point spin_coeff).
Let equiv_frames:=spin_fiber_axis_frames V a d charts det.
Local Definition two:merely (lifts <~> BAut Bool):=
 spin_fiberwise_kernel V a d (Trunc_functor (-1) (fun e=>(path_universe_uncurried e.1)^) charts) det.
Local Definition connected (s:lifts):IsConnected (Tr 1) (F s).
Proof.
 pose proof (spin_hopf_sphere_fibers (fun _:Unit=>V) (fun _=>a) (fun _=>d) (fun _=>charts) (tt;s)) as e.
 strip_truncations. exact (@isconnected_equiv' (Tr 1) _ _ e^-1%equiv (@isconnected_pred 1 _ (isconnected_sn 1))).
Defined.
Definition tangent_pi_two (t0:axis_frames a):merely (Pi1 [axis_frames a,t0]<~>Bool).
Proof.
 revert t0. simple refine (equiv_ind equiv_frames _ _). intro s.
 pose (move:=@Build_pEquiv' [sig F,s] [axis_frames a,equiv_frames s] equiv_frames idpath).
 pose (loops:=@pi_of_sphere_bundle _ lifts F connected (spin_kernel_truncated lifts two) s).
 pose proof two as k. strip_truncations.
 refine (Trunc_functor (-1) (fun e=>e oE equiv_ap k s.1 s.1 oE loops oE
   (equiv_groupisomorphism (groupiso_pi_functor 0 move))^-1) (sign_paths_two _ _)).
Defined.
End OneFiber.
