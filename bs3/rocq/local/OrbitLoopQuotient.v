From HoTT Require Import Basics Types HSet Pointed Truncations HFiber Colimits.Pushout.
From HoTT.Homotopy Require Import Join HomotopyGroup.
Require Import OrbitSimpleConnectivity TorsorCoordinates ProjectivePlane WindingPushout DiagonalCharts.
Require OctahedralFrames.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** A connected pushout is simply connected if every pair of compatible
    maps to a 1-type kills the vertex loops. The common branch may kill
    a whole stabilizer, so no single generator need be specified. *)
Definition pushout_from_loop_relations `{Univalence} {D L W:Type} (d:D)(l:D->L)(r:D->W)
  (cd:IsConnected (Tr 0) D)(cl:IsConnected (Tr 0) L)(cw:IsConnected (Tr 0) W)
  (relations:forall (Z:Type)(z:IsTrunc 1 Z)(g:L->Z)(h:W->Z)(b:g o l == h o r),
    (forall p:l d=l d, ap g p=1) * (forall p:r d=r d, ap h p=1)) :
  IsConnected (Tr 1) (Pushout l r).
Proof.
  apply isconnected_from_elim. intros Z hz f.
  pose (g:=f o pushl' l r). pose (h:=f o pushr' l r).
  pose (b:=fun x=>ap f (pglue' l r x)).
  pose (lr:=relations Z hz g h b).
  pose (bl:=null_from_loops (l d) cl hz g (fst lr)).
  pose (br:=null_from_loops (r d) cw hz h (snd lr)).
  pose (cross:=(bl (l d) @ b d) @ (br (r d))^).
  exists (g (l d)). refine (Pushout_ind _ (fun x=>(bl x)^) (fun y=>(cross @ br y)^) _).
  intro x. pose proof (@merely_path_is0connected _ _ cd d x) as p. strip_truncations. destruct p.
  rewrite (@transport_paths_Fl _ _ f).
  change ((b d)^ @ (bl (l d))^ = (((bl (l d) @ b d) @ (br (r d))^) @ br (r d))^).
  rewrite concat_pV_p. apply inverse,inv_pp.
Defined.

Module OrbitLoopQuotient.
Module D := DiagonalCharts.RotatingDiagonal.
Module W := OctahedralFrames.OctahedralFrames.
Module R := W.R.
Module M := W.M.
Local Definition diagonal_inhabited `{Univalence}(T:R.base) : merely (M.diagonals T).
Proof. destruct T as [U q]. strip_truncations. destruct q. exact (tr (M.diagonals_at_origin^-1 M.main_diagonal)). Defined.
Definition forget_marks_connected `{Univalence} : IsConnMap (Tr 0) W.forget_marks.
Proof.
  intro w. refine (@isconnected_equiv' (Tr 0) _ _ (M.incidence_fiber W.frames_at w)^-1%equiv _).
  exact (@isconnected_join _ (-1) (-1) _ _ (contr_inhabited_hprop _ (D.axes_inhabited w.1))
     (contr_inhabited_hprop _ (diagonal_inhabited w.1))).
Defined.
Definition overlap_connected `{Univalence} : IsConnected (Tr 0) W.marked_overlap :=
  @isconnected_conn_map_isconnected (Tr 0) _ _ W.forget_marks forget_marks_connected W.frames_connected.
End OrbitLoopQuotient.
