From HoTT Require Import Basics Types Truncations HFiber.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require Import FlagCells FlagDisk FlagSubcomplex SignedFlags CapDisks.
Require ColoredCaps AxisCharts DiagonalCharts.
Local Open Scope path_scope.
Module CapCoordinates.
Module C:=ColoredCaps.ColoredCaps.
Module S:=SignedFlags.
Local Definition layer (p:FlagPresentation)(k:Bool+Unit)(c:flag_triangle p):flag_vertex p :=
 match k with inl true=>flag_src p (flag_first p c) | inl false=>flag_tgt p (flag_first p c)
 | inr _=>flag_tgt p (flag_last p c) end.
Local Definition layer_change {P Q:FlagPresentation}(e:P=Q)(k:Bool+Unit)(c:flag_triangle P):
 transport flag_vertex e (layer P k c)=layer Q k (transport flag_triangle e c).
Proof. destruct e;reflexivity. Defined.
Local Definition witness (v:UnitVertex): (Bool+Unit)*flag_triangle full_presentation :=
 match v with
 | V_v00=>(inl true,inl F_t00010)
 | V_v01=>(inl true,inl F_t10010)
 | V_v10=>(inl true,inr tt)
 | V_v11=>(inl true,inl F_t01001)
 | V_v20=>(inl true,inl F_t00002)
 | V_v21=>(inl true,inl F_t00102)
 | V_e000=>(inl false,inr tt)
 | V_e001=>(inl false,inl F_t00101)
 | V_e010=>(inl false,inl F_t01001)
 | V_e011=>(inl false,inl F_t01101)
 | V_e100=>(inl false,inl F_t00010)
 | V_e101=>(inl false,inl F_t00110)
 | V_e110=>(inl false,inl F_t10010)
 | V_e111=>(inl false,inl F_t10110)
 | V_e200=>(inl false,inl F_t00020)
 | V_e201=>(inl false,inl F_t01020)
 | V_e210=>(inl false,inl F_t10020)
 | V_e211=>(inl false,inl F_t11020)
 | V_f000=>(inr tt,inr tt)
 | V_f100=>(inr tt,inl F_t10001)
 | V_f010=>(inr tt,inl F_t01001)
 | V_f110=>(inr tt,inl F_t11001)
 | V_f001=>(inr tt,inl F_t00101)
 | V_f101=>(inr tt,inl F_t10101)
 | V_f011=>(inr tt,inl F_t01101)
 | V_f111=>(inr tt,inl F_t11101)
 end.
Local Definition witness_ok (v:UnitVertex):layer full_presentation (fst (witness v)) (snd (witness v))=v.
Proof. destruct v;reflexivity. Defined.
Local Definition raw_labels `{Univalence}(v:UnitVertex):flag_vertex S.P0 :=
 layer S.P0 (fst (witness v)) (S.lf_equiv (S.numbered_face_equiv (snd (witness v)))).
Local Definition vertex_beta `{Univalence}(v:UnitVertex):
 transport flag_vertex S.signed_coordinates_with_faces.1 v=raw_labels v :=
 ap (transport flag_vertex S.signed_coordinates_with_faces.1) (witness_ok v)^ @
 layer_change S.signed_coordinates_with_faces.1 _ _ @
 ap (layer S.P0 _) (S.signed_coordinates_with_faces.2 _).
Local Definition sub_change `{Funext} {P Q:FlagPresentation}(p:P=Q)(a:flag_vertex P->Bool)
 (b:flag_vertex Q->Bool)(h:forall v,a v=b (transport flag_vertex p v)):
 flag_subcomplex P a=flag_subcomplex Q b.
Proof. destruct p. apply (ap (flag_subcomplex P)), path_forall. exact h. Defined.
Local Definition coordinate_transfer `{Univalence}(a:UnitVertex->Bool) (b:flag_vertex S.P0->Bool)
 (k:Contr (flag_realization (flag_subcomplex full_presentation a)))(h:forall v,a v=b (raw_labels v)):
 Contr (flag_realization (flag_subcomplex S.P0 b)) :=
 transport (fun p=>Contr (flag_realization p))
 (sub_change S.signed_coordinates_with_faces.1 a b (fun v=>h v @ (ap b (vertex_beta v))^)) k.
Local Instance axes_decidable : DecidablePaths S.Axis.
Proof. intros i j. destruct i,j; first [left;reflexivity|right;discriminate]. Defined.
Local Definition axis_label := AxisCharts.axis_color (fun _:S.Axis=>Bool) S.x0.
Definition axis_disk `{Univalence}(s:Bool):
 Contr (flag_realization (flag_subcomplex S.P0 (C.keep S.P0 axis_label s))).
Proof.
 destruct s.
 - refine (coordinate_transfer _ _ AxisPlus.closed_cap_contract _). intros [];reflexivity.
 - refine (coordinate_transfer _ _ AxisMinus.closed_cap_contract _). intros [];reflexivity.
Defined.

Local Instance finite_axis : Finite S.Axis := finite_equiv' (Fin 3) S.three_axes _.
Local Instance finite_boolean : Finite Bool:=DiagonalCharts.RotatingDiagonal.bool_finite.
Local Definition axis_inh:merely S.Axis:=tr S.x0.
Local Definition other_inh (m:S.Axis):merely (other_axis S.Axis m):=tr (S.pick_axis m true).
Local Definition tag (s:Bool)(x:Hemisphere.cap_label Bool):Bool :=
 match x with inl t=>if dec (s=t) then true else false | inr _=>true end.
Local Definition tag_self (s:Bool):tag s (inl s)=true.
Proof. destruct s;reflexivity. Defined.
Local Definition tag_opposite (s:Bool):tag s (inl (negb s))=false.
Proof. destruct s;reflexivity. Defined.
Local Definition seen `{Funext}{A:Type} `{Finite A}
 (hB:Finite Bool)(h:merely A)(f:A->Bool)(s:Bool)(x:A)(e:f x=s):
 tag s (@DiagonalCharts.consensus H A Bool H0 hB h f)=true.
Proof.
 unfold DiagonalCharts.consensus. destruct (@DiagonalCharts.test H A Bool H0 hB h f) as [[u p]|n].
 - exact (ap (fun z=>tag s (inl z)) ((p x)^@e) @ tag_self s).
 - reflexivity.
Defined.
Local Definition absent `{Funext}{A:Type} `{Finite A}
 (hB:Finite Bool)(h:merely A)(f:A->Bool)(s:Bool)(all:forall x,f x=negb s):
 tag s (@DiagonalCharts.consensus H A Bool H0 hB h f)=false.
Proof.
 unfold DiagonalCharts.consensus. destruct (@DiagonalCharts.test H A Bool H0 hB h f) as [[u p]|n].
 - simple refine (Trunc_rec _ h). intro x. exact (ap (fun z=>tag s (inl z)) ((p x)^@all x) @ tag_opposite s).
 - destruct (n (negb s;all)).
Defined.
Section DiagonalLabels.
Context (fi:Finite S.Axis)(fb:Finite Bool)(inh:merely S.Axis)(inh_other:forall i,merely (other_axis S.Axis i)).
Local Definition diagonal_label `{Funext}:= @DiagonalCharts.diagonal_color _ S.Axis Bool fi fb inh inh_other
 (fun _:S.Axis=>Bool) (fun _ x=>x).
Local Opaque DiagonalCharts.consensus.
Local Ltac prepare s b :=
 unfold C.keep, diagonal_label, raw_labels, layer, witness, S.P0, S.lf_equiv, S.numbered_face_equiv;
 cbn; try unfold DiagonalCharts.edge_color; try unfold DiagonalCharts.face_color;
 match goal with |- context [@DiagonalCharts.consensus ?fe ?dom Bool ?en ?bo ?inh ?f] =>
   change (tag s (@DiagonalCharts.consensus fe dom Bool en bo inh f)=b)
 end.
Local Ltac no_sign side := prepare side false;
 match goal with |- tag ?s (@DiagonalCharts.consensus ?fe ?dom Bool ?en ?bo ?inh ?f)=false =>
 refine (@absent fe dom en bo inh f s _) end.
Local Ltac has_sign side x := prepare side true;
 match goal with |- tag ?s (@DiagonalCharts.consensus ?fe ?dom Bool ?en ?bo ?inh ?f)=true =>
 exact (@seen fe dom en bo inh f s x idpath) end.
Definition generic_diagonal_disk `{Univalence}(s:Bool):
 Contr (flag_realization (flag_subcomplex S.P0 (C.keep S.P0 diagonal_label s))).
Proof.
 destruct s.
 - refine (coordinate_transfer _ _ DiagonalPlus.closed_cap_contract _). intros [].
   + reflexivity.
   + reflexivity.
   + reflexivity.
   + reflexivity.
   + reflexivity.
   + reflexivity.
   + symmetry. no_sign true. intros [j d]. destruct j; first [reflexivity|destruct (d idpath)].
   + symmetry. has_sign true (S.pick_axis S.x0 false).
   + symmetry. has_sign true (S.pick_axis S.x0 true).
   + symmetry. has_sign true (S.pick_axis S.x0 true).
   + symmetry. no_sign true. intros [j d]. destruct j; first [reflexivity|destruct (d idpath)].
   + symmetry. has_sign true (S.pick_axis S.x1 false).
   + symmetry. has_sign true (S.pick_axis S.x1 true).
   + symmetry. has_sign true (S.pick_axis S.x1 true).
   + symmetry. no_sign true. intros [j d]. destruct j; first [reflexivity|destruct (d idpath)].
   + symmetry. has_sign true (S.pick_axis S.x2 false).
   + symmetry. has_sign true (S.pick_axis S.x2 true).
   + symmetry. has_sign true (S.pick_axis S.x2 true).
   + symmetry. no_sign true. intros [];reflexivity.
   + symmetry. has_sign true S.x0.
   + symmetry. has_sign true S.x1.
   + symmetry. has_sign true S.x0.
   + symmetry. has_sign true S.x2.
   + symmetry. has_sign true S.x0.
   + symmetry. has_sign true S.x1.
   + symmetry. has_sign true S.x0.
 - refine (coordinate_transfer _ _ DiagonalMinus.closed_cap_contract _). intros [].
   + reflexivity.
   + reflexivity.
   + reflexivity.
   + reflexivity.
   + reflexivity.
   + reflexivity.
   + symmetry. has_sign false (S.pick_axis S.x0 true).
   + symmetry. has_sign false (S.pick_axis S.x0 true).
   + symmetry. has_sign false (S.pick_axis S.x0 false).
   + symmetry. no_sign false. intros [j d]. destruct j; first [reflexivity|destruct (d idpath)].
   + symmetry. has_sign false (S.pick_axis S.x1 true).
   + symmetry. has_sign false (S.pick_axis S.x1 true).
   + symmetry. has_sign false (S.pick_axis S.x1 false).
   + symmetry. no_sign false. intros [j d]. destruct j; first [reflexivity|destruct (d idpath)].
   + symmetry. has_sign false (S.pick_axis S.x2 true).
   + symmetry. has_sign false (S.pick_axis S.x2 true).
   + symmetry. has_sign false (S.pick_axis S.x2 false).
   + symmetry. no_sign false. intros [j d]. destruct j; first [reflexivity|destruct (d idpath)].
   + symmetry. has_sign false S.x0.
   + symmetry. has_sign false S.x1.
   + symmetry. has_sign false S.x0.
   + symmetry. has_sign false S.x2.
   + symmetry. has_sign false S.x0.
   + symmetry. has_sign false S.x1.
   + symmetry. has_sign false S.x0.
   + symmetry. no_sign false. intros [];reflexivity.
Defined.
End DiagonalLabels.
Definition diagonal_disk `{Univalence} := generic_diagonal_disk finite_axis finite_boolean axis_inh other_inh.
End CapCoordinates.
