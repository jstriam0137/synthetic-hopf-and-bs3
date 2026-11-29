From HoTT Require Import Basics Types HSet HFiber Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require Import ClassExtensionData ClassExtensionMorphism TwoGeneratorWord.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module ExtensionWords.
Module W:=TwoGeneratorWord.TwoGeneratorWord.
Record lifts {G:Group}(e:extension_data G)(a c:G):={
 first_lift:total e; second_lift:total e;
 over_first:proj e first_lift=a; over_second:proj e second_lift=c
}.
Arguments first_lift {_ _ _ _} _.
Arguments second_lift {_ _ _ _} _.
Arguments over_first {_ _ _ _} _.
Arguments over_second {_ _ _ _} _.
Definition read {G:Group}{e:extension_data G}{a c:G}(s:lifts e a c):=W.value (first_lift s)(second_lift s).
Definition has {G:Group}{e:extension_data G}{a c:G}(s:lifts e a c)(w:W.word)(d:coeff e):=
 read s w=vert e d.
Definition over {G:Group}{e:extension_data G}{a c:G}(s:lifts e a c)(w:W.word):
 proj e(read s w)=W.value a c w:=
 W.natural (proj e) _ _ w @ ap011 (fun a b=>W.value a b w) (over_first s) (over_second s).
Section Map.
Context {G H:Group}{e:extension_data G}{h:extension_data H}{j:GroupHomomorphism G H}
 (m:extension_map e h j){a c:G}(s:lifts e a c).
Definition image:lifts h (j a)(j c):=
 @Build_lifts H h (j a)(j c) (map_lift m (first_lift s))(map_lift m (second_lift s))
 (map_proj m _ @ ap j (over_first s)) (map_proj m _ @ ap j (over_second s)).
Definition image_has (w:W.word)(d:coeff e)(rel:has s w d):has image w (map_coeff m d):=
 (W.natural (map_lift m) _ _ w)^ @ ap (map_lift m) rel @ map_vert m d.
End Map.
Section Pull.
Context {G H:Group}{e:extension_data G}{h:extension_data H}{j:GroupHomomorphism G H}
 (m:extension_map e h j)
 (lift_any:forall a y,proj h y=j a -> merely {x:total e & prod(proj e x=a)(map_lift m x=y)})
 (detect:forall v u,proj e v=mon_unit -> map_lift m v=vert h(map_coeff m u) -> v=vert e u)
 (a c:G)(s:lifts h (j a)(j c)).
Definition lift_words:merely {t:lifts e a c & forall w d,
 W.value a c w=mon_unit -> has s w (map_coeff m d) -> has t w d}.
Proof.
 pose proof (lift_any a _ (over_first s)) as x. pose proof (lift_any c _ (over_second s)) as y.
 strip_truncations. destruct x as [x [px kx]],y as [y [py ky]].
 apply tr. pose (t:=@Build_lifts G e a c x y px py). exists t. intros w d zero rel.
 apply detect. 1:exact (over t w @ zero).
 exact (W.natural (map_lift m) x y w @ ap011 (fun a b=>W.value a b w) kx ky @ rel).
Defined.
End Pull.
End ExtensionWords.
