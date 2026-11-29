From HoTT Require Import Basics Types Truncations HFiber.
From HoTT.Homotopy Require Import Join.
From HoTT.Colimits Require Import Coeq.
Require Import IncidenceFans.
Require FlagNormalChart.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module AngularCapLift.
Section Chart.
Context {Q Y:Type}(g:Q->Y)(origin:Y).
Definition cover := {q:Q & origin=g q}.
Definition map := @pr1 _ (fun q=>origin=g q).
Definition label (x:Q)(r:origin=g x) : hfiber map x := ((x;r);1).
Definition over_edge {x y:Q}(e:x=y)(a:origin=g x)(b:origin=g y)(square:a @ ap g e=b) :
 {p:(label x a).1=(label y b).1 & ap map p @ (label y b).2=(label x a).2 @ e}.
Proof. destruct e. refine (let t:=((concat_p1 a)^ @ square) in _). destruct t. exact (1;1). Defined.
Definition radial_chart : g o map == const origin := fun z=>z.2^.
Definition radial_image {S:Type}(s:S) :
  functor_join (fun _:Unit=>s) (g o map) == functor_join (fun _:Unit=>s) (fun _=>origin) :=
  functor2_join (fun _=>1) radial_chart.
End Chart.

Section Square.
Context {V:Type}(b:Bool).
Local Notation F := (FlagNormalChart.FlagNormalChart.f Bool V).
Local Notation G := (FlagNormalChart.FlagNormalChart.g Bool V).
Local Notation small := (FlagNormalChart.FlagNormalChart.subdivision_join Bool V).
Local Definition color (u:(Bool*V)+(Bool+V)) : Bool+V :=
  match u with inl a=>inr (snd a) | inr x=>x end.
Definition square_member (u:(Bool*V)+(Bool+V)) := IncidenceFans.member b (color u).
Definition square_ray (u:(Bool*V)+(Bool+V)) (m:square_member u) : joinl b=small (coeq u).
Proof. destruct u as [[d v]|[d|v]]; exact (IncidenceFans.spoke b (color _) m). Defined.
Definition square_dart (e:(Bool*V)*Bool) (left:square_member (F e))(right:square_member (G e)):
 square_ray _ left @ ap small (cglue e) = square_ray _ right.
Proof.
  refine (whiskerL _ (@Coeq_rec_beta_cglue _ _ F G _
    (FlagNormalChart.FlagNormalChart.collapse_node Bool V)
    (FlagNormalChart.FlagNormalChart.collapse_edge Bool V) e) @ _).
  destruct e as [[d v] [|]].
  - change (b=d) in right. destruct right. apply concat_pV.
  - apply concat_p1.
Defined.
End Square.
Section Hexagon.
Context {C E D V:Type}(v:D->C)(e:D->E)(corner:C->Bool+V)(edge:E->V)
  (inc:forall d,IncidenceFans.incident (corner (v d)) (edge (e d)))(b:Bool).
Local Notation chart := (IncidenceFans.compress v e corner edge inc).
Local Notation color := (IncidenceFans.color corner edge).
Definition hexagon_ray (u:C + E)(m:IncidenceFans.member b (color u)):joinl b=chart (coeq u) :=
  IncidenceFans.spoke b (color u) m.
Definition hexagon_dart (d:D)(left:IncidenceFans.member b (corner(v d)))
  (right:IncidenceFans.member b (inr (edge(e d)))):
  hexagon_ray (inl(v d)) left @ ap chart (cglue d) = hexagon_ray (inr(e d)) right :=
  IncidenceFans.IncidenceFans.incidence v e corner edge inc b d left.
End Hexagon.
End AngularCapLift.
