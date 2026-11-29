From HoTT Require Import Basics Types Truncations.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces.BAut Require Import Bool.
Require Import SignedFlags SignedAntipode FlagCells VertexLinks.
Require ColoredCaps.
Local Open Scope path_scope.
Module VertexAntipode.
Module C:=ColoredCaps.ColoredCaps.
Module K:=VertexLinks.VertexLinks.

Local Definition rank {I L} (v:flag_vertex (signed_axis_presentation I L)):SignedFlags.Axis :=
 match v with inl _=>x0 |inr (inl _)=>x1|inr (inr _)=>x2 end.
Local Definition renumber {I L M} (f:forall i:I,L i->M i)
 (v:flag_vertex (signed_axis_presentation I L)):flag_vertex (signed_axis_presentation I M):=
 match v with inl z => inl (z.1; f z.1 z.2)
 |inr (inl z)=>inr (inl (z.1;fun j=>f j.1 (z.2 j)))
 |inr (inr z)=>inr (inr (fun i=>f i (z i))) end.
Local Definition vertex_transport {I L M}(p:L=M)(v:flag_vertex (signed_axis_presentation I L)):
 transport (fun L=>flag_vertex (signed_axis_presentation I L)) p v =
 renumber (fun i=>transport idmap (apD10 p i)) v.
Proof. destruct p. destruct v as [[i s]|[[i f]|f]];reflexivity. Defined.
Local Definition point_natural {I L M} (p:L=M)(v:flag_vertex (signed_axis_presentation I L)):
 transport (signed_axis_sphere I) p (C.flag_point _ v) =
 C.flag_point _ (transport (fun L=>flag_vertex (signed_axis_presentation I L)) p v).
Proof. destruct p. reflexivity. Defined.
Local Definition swap_free `{Univalence} (Z:BAut Bool):forall x:Z,negb_baut_bool Z x<>x.
Proof. baut_reduce. rewrite negb_baut_bool_bool_negb. intros [] p;discriminate p. Defined.
Local Definition same_index {I} (h:IsHSet I) (L:I->Type) i (x y:L i)
 (p:(i;x)=(i;y):>sig L):x=y.
Proof. pose (q:=pr2_path p). refine (_ @ q).
 exact (ap (fun t:i=i=>transport L t x) (path_ishprop 1 (pr1_path p))). Defined.

Section Reflection.
Context `{Univalence} (I:Type)(L:I->Type)(h:forall i,merely (L i<~>Bool)).
Local Notation P:=(signed_axis_presentation I L).
Local Definition rev (i:I):L i->L i:= negb_baut_bool (SignedAntipode.sign_type _ (h i)).
Definition opposite (v:flag_vertex P):=renumber rev v.
Definition opposite_point (v:flag_vertex P):signed_axis_antipode I L h (C.flag_point P v)=C.flag_point P (opposite v).
Proof.
 pose (p:=sign_reversal_path I L h). refine (point_natural p v @ ap (C.flag_point P) (vertex_transport p v @ _)).
 apply (ap (fun f=>renumber f v)), path_forall. intro i. apply path_forall. intro x.
 unfold p,sign_reversal_path. rewrite apD10_path_forall. apply transport_path_universe.
Defined.
Definition opposite_distinct (hi:IsHSet I)(inh:merely I)(others:forall i,merely (other_axis I i))
 (v:flag_vertex P):opposite v<>v.
Proof.
 destruct v as [[i x]|[[m f]|f]];intro p.
 - apply (swap_free (SignedAntipode.sign_type _ (h i)) x). exact (same_index hi L i _ _ (path_sum_inl _ p)).
 - pose proof (others m) as j. strip_truncations.
   apply (swap_free (SignedAntipode.sign_type _ (h j.1)) (f j)).
   exact (apD10 (same_index hi (fun i=>forall j:other_axis I i,L j.1) m _ _ (path_sum_inl _ (path_sum_inr _ p))) j).
 - strip_truncations. apply (swap_free (SignedAntipode.sign_type _ (h inh)) (f inh)). exact (apD10 (path_sum_inr _ (path_sum_inr _ p)) inh).
Defined.
Definition opposite_nonincident (v:flag_vertex P):K.incident P v (opposite v)->Empty.
Proof.
 intros [[e b] p].
 pose (q:=ap (fun z:flag_vertex P*flag_vertex P=> (rank (fst z),rank (snd z))) p).
 assert (r:rank (opposite v)=rank v) by (destruct v as [z|[z|z]];reflexivity).
 pose (s:=(ap fst q) @ r^ @ (ap snd q)^).
 destruct e as [a|[a|a]], b;discriminate s.
Defined.
End Reflection.
End VertexAntipode.
