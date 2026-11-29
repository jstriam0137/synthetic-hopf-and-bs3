From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require Import ClassExtensionData ClassExtensionMorphism ExtensionWords.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module PairedWords.
Module L:=ExtensionWords.ExtensionWords.
Module W:=L.W.
Section Pairs.
Context {G:Group}{x y z:extension_data G}(p:extension_map x y (@grp_homo_id G))
 (q:extension_map x z (@grp_homo_id G))(combine:coeff y->coeff z->coeff x)
 (choose:forall g a b,proj y a=g -> proj z b=g ->
   merely {u:total x & prod (proj x u=g) (prod (map_lift p u=a) (map_lift q u=b))})
 (identify:forall u,proj x u=mon_unit -> forall a b,
  map_lift p u=vert y a -> map_lift q u=vert z b -> u=vert x(combine a b))
 (a c:G)(s:L.lifts y a c)(t:L.lifts z a c).
Definition joint:merely {l:L.lifts x a c & forall w d e, W.value a c w=mon_unit ->
 L.has s w d -> L.has t w e -> L.has l w (combine d e)}.
Proof.
 pose proof (choose a _ _ (L.over_first s)(L.over_first t)) as h.
 pose proof (choose c _ _ (L.over_second s)(L.over_second t)) as k.
 strip_truncations. destruct h as [u [hu [su tu]]],k as [v [hv [sv tv]]].
 apply tr. pose (l:=@L.Build_lifts G x a c u v hu hv). exists l. intros w d e zero ds et.
 apply identify. 1:exact (L.over l w @ zero).
 - exact (W.natural (map_lift p) u v w @ ap011 (fun b c=>W.value b c w) su sv @ ds).
 - exact (W.natural (map_lift q) u v w @ ap011 (fun b c=>W.value b c w) tu tv @ et).
Defined.
End Pairs.
End PairedWords.
