From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
From HoTT.Spaces.Finite Require Import Finite.
Require Import OrbitDimension MarkedDimension FlagCells FlagDimension BoundaryCochains TorusClass.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module FlagTopCochains.
Module C:=BoundaryCochains.BoundaryCochains.
Module T:=TorusClass.TorusClass.
Section Flags.
Context `{Univalence} {I:Type}(F:I->FlagPresentation)(Q:forall t,flag_realization (F t)->Type).
Local Definition l t:=FlagCells.boundary_loop (F t).
Local Definition r t:=@fst (flag_triangle (F t)) Circle.
Definition regions:={t:I & flag_triangle (F t)}.
Definition region_fiber (u:regions):=Q u.1 (pushr u.2).
Definition region_charts:=forall u:regions,Circle<~>region_fiber u.
Local Definition boundary:=C.boundary l r Q.
Local Definition torus_chart (c:region_charts): (regions*T.torus)%type <~> boundary.
Proof.
 refine ((C.change_side l r Q)^-1 oE _). snapply equiv_adjointify.
 - intros [[t i] [x y]]. exact (t;((i,x);c (t;i) y)).
 - intros [t [[i x] q]]. exact ((t;i),(x,(c (t;i))^-1 q)).
 - intros [t [[i x] q]]. apply (ap (fun k=> (t;((i,x);k)))),eisretr.
 - intros [[t i] [x y]]. apply (ap (fun k=>((t;i),(x,k)))),eissect.
Defined.
Definition total:={t:I & sig (Q t)}.
Context (A:AbGroup).
Local Notation Y:=K(A,3).
Local Definition raw (c:region_charts)(a:regions->A)(u:boundary):loops Y:=
 let z:=(torus_chart c)^-1 u in T.single A (a (fst z)) (snd z).
Definition realize (c:region_charts)(a:regions->A):total->Y :=
 C.cocycle (C.source l r Q) (C.target l r Q) Y (raw c a) o C.total_chart l r Q.
Local Definition skeleton_dimension (dv:dimension_at_most 1 (corner_frames F Q))
 (de:dimension_at_most 1 (edge_frames F Q)):dimension_at_most 2 (C.vertices l r Q) :=
 dimension_fiberwise_coeq (fun t=>flag_src (F t)) (fun t=>flag_tgt (F t)) (fun t x=>Q t (pushl x))
  1 (dimension_succ 1 _ dv) de.
Context (dv:dimension_at_most 1 (corner_frames F Q)) (de:dimension_at_most 1 (edge_frames F Q))
 (df:dimension_at_most 1 (face_frames F Q))(fin:Finite regions).
Local Definition normalize_boundary (c:region_charts)(k:boundary->loops Y):
 merely {a:regions->A & raw c a=k}.
Proof.
 pose (d:=fun i:regions=>fun y:T.torus=>k (torus_chart c (i,y))).
 pose (a:=fun i=>T.coefficient A (d i)).
 pose (U:=fun i:regions=>T.single A (a i)=d i).
 assert (m:merely (forall i,U i)).
 { exact (@center _ (@finite_sections_connected _ _ fin (-1) U
  (fun i=>contr_inhabited_hprop (merely (U i)) (T.normalization A (d i))))). }
 strip_truncations. apply tr. exists a. apply path_forall. intro u.
 pose (z:=(torus_chart c)^-1 u).
 refine (apD10 (m (fst z)) (snd z) @ _). unfold d.
 refine (ap (k o torus_chart c) _ @ ap k (eisretr (torus_chart c) u)).
 change ((fst z,snd z)=z). destruct z;reflexivity.
Defined.
Definition complete (c:region_charts)(f:total->Y):
 merely {a:regions->A & realize c a=f}.
Proof.
 pose (e:=C.total_chart l r Q).
 pose (g:=f o e^-1).
 pose proof (C.normalize (C.source l r Q) (C.target l r Q) Y
   (C.dimension_null 2 _ (skeleton_dimension dv de) Y (isconnected_em 2))
   (C.dimension_null 2 _ (dimension_succ 1 _ df) Y (isconnected_em 2)) g) as h.
 strip_truncations. destruct h as [k m]. pose proof (normalize_boundary c k) as n.
 strip_truncations. destruct n as [a p]. apply tr. exists a.
 unfold realize. rewrite p. apply path_forall. intro x.
 exact (apD10 m (e x) @ ap f (eissect e x)).
Defined.
Definition relation (c:region_charts)(a b:regions->A) :=
 C.gauge (C.source l r Q) (C.target l r Q) Y (raw c a) (raw c b).
Definition complete_relation (c:region_charts)(a b:regions->A):
 (realize c a=realize c b) <-> relation c a b.
Proof.
 pose (e:=C.total_chart l r Q). pose (v:=fun k=>C.cocycle (C.source l r Q) (C.target l r Q) Y (raw c k)).
 split.
 - intro p. apply C.path_gauge. apply path_forall. intro x.
   exact (ap (v a) (eisretr e x)^ @ apD10 p (e^-1 x) @ ap (v b) (eisretr e x)).
 - intro r'. exact (ap (fun k=> k o e) (C.gauge_path _ _ Y _ _ r')).
Defined.
End Flags.
End FlagTopCochains.
