From HoTT Require Import Basics Types Truncations HSet.
From HoTT.Spaces.Finite Require Import Finite.
Require Import SignedFlags AxisCharts DiagonalCharts EquatorPolygon.
Require FlagNormalChart FlagSharedNormal SquareFlagCompression.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module FlagSquareColors.
Local Notation Rb := RotationTorsors.RotationTorsors.base.
Local Notation axes := RotationTorsors.RotationTorsors.axes.
Local Notation signs := RotationTorsors.RotationTorsors.signs.
Local Notation axis_fin := DiagonalCharts.RotatingDiagonal.finite_axes.
Local Notation pole_fin := DiagonalCharts.RotatingDiagonal.finite_poles.
Local Existing Instance axis_fin.
Local Existing Instance pole_fin.
Section Flag.
Context `{Univalence} (T:Rb)(i:axes T)(d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Notation L := (signs T).
Local Notation V := (L i).
Local Notation J := (other_axis (axes T) i).
Local Notation P := (DiagonalCharts.RotatingDiagonal.poles T d).
Local Notation side := (DiagonalCharts.RotatingDiagonal.side_at T d).
Local Notation poles := (DiagonalCharts.RotatingDiagonal.orientation_at_vertex T d i).
Local Notation transfer := (FlagNormalChart.FlagNormalChart.diagonal_transfer T d i).
Local Notation corners := (FlagNormalChart.FlagNormalChart.corners T i d).
Local Notation sides := (FlagNormalChart.FlagNormalChart.sides T i d).
Local Notation idx := (FlagNormalChart.FlagNormalChart.normal_other_labels T i d).
Local Notation Z := (FlagNormalChart.FlagNormalChart.Z T i).
Local Notation flip := (FlagNormalChart.FlagNormalChart.flip Z).
Local Notation other := (DiagonalCharts.RotatingDiagonal.others_exist T).
Local Definition ray (s:V)(k:axes T):side k (transfer k s)=poles s.
Proof. apply path_sigma_hprop,path_sigma_hprop,path_forall. intro v. apply FlagSharedNormal.FlagSharedNormal.choose_face. Defined.
Definition corner_color (b:Bool)(s:V):
 let c:=corners (b,s) in side c.1.1 c.2 = poles s := ray s _.
Definition side_value (s:V)(j:J) : side j.1 (sides (inr s) j)=poles s := ray s _.
Definition normal_value (b:Bool)(j:J) : side j.1 (sides (inl b) j)=poles (flip b (idx j)) := ray _ _.
Definition constant_side (s:V):
 DiagonalCharts.edge_color other L side i (sides (inr s)) = inl (poles s).
Proof.
  unfold DiagonalCharts.edge_color,DiagonalCharts.consensus.
  destruct DiagonalCharts.test as [[u h]|no].
  - apply (ap inl). simple refine (Trunc_rec _ (other i)). intro j. exact ((h j)^ @ side_value s j).
  - destruct (no (poles s;side_value s)).
Defined.
Definition mixed_side (b:Bool) :
 DiagonalCharts.edge_color other L side i (sides (inl b)) = inr tt.
Proof.
  unfold DiagonalCharts.edge_color,DiagonalCharts.consensus.
  destruct DiagonalCharts.test as [[u h]|no]; [|reflexivity].
  exfalso. pose proof (OctahedralFrames.OctahedralFrames.sign_chart T i) as chart. strip_truncations.
  pose (fl:=equiv_adjointify (flip b) (flip b) (FlagNormalChart.FlagNormalChart.flip_square Z b) (FlagNormalChart.FlagNormalChart.flip_square Z b)).
  pose (read:=chart oE poles^-1). pose (e:=poles oE fl oE idx).
  assert (same:forall z:Bool,z=read u).
  { intro z. pose (g:=read oE e). refine ((eisretr g z)^ @ ap read _).
    exact ((normal_value b (g^-1 z))^ @ h (g^-1 z)). }
  exact (true_ne_false (same true @ (same false)^)).
Defined.
Local Definition C := {u:SignedFlags.Edge (axes T) L &
  DiagonalCharts.edge_color other L side u.1 u.2=inr tt}.
Definition mixed_corner (b:Bool): C := ((i;sides (inl b));mixed_side b).
Definition positive_corner : C := ((i;FlagNormal.FlagNormal.normal_sign T i d);
  FlagSharedNormal.FlagSharedNormal.normal_is_mixed T i d).
Definition observed_positive : mixed_corner true=positive_corner.
Proof. apply path_sigma_hprop. apply (ap (fun h=>@exist _ (fun m=>forall j:other_axis (axes T) m,L j.1) i h)).
  apply path_forall. exact (FlagNormalChart.FlagNormalChart.positive_normal_component T i d).
Defined.
Local Definition same_index {K} (h:IsHSet K)(B:K->Type) (k:K)(x y:B k)(p:(k;x)=(k;y):>sig B):x=y.
Proof. pose (q:=pr2_path p). refine (_ @ q).
 exact (ap (fun t:k=k=>transport B t x) (path_ishprop 1 (pr1_path p))). Defined.
Definition observed_negative : mixed_corner false<>positive_corner.
Proof.
  intro bad. apply false_ne_true.
  assert (p:sides (inl false)=sides (inl true)).
  { exact (same_index (OctahedralOrbits.OctahedralOrbits.axes_set T)
    (fun m=>forall j:other_axis (axes T) m,L j.1) i _ _
    (ap pr1 (bad @ observed_positive^))). }
  exact (@path_sum_inl Bool V false true (equiv_inj sides p)).
Defined.
Definition normal_bit_identification (dec:forall x:C,Decidable (x=positive_corner))(b:Bool):
 (if dec (mixed_corner b) then true else false)=b.
Proof.
  destruct b; destruct (dec _) as [y|n]; try reflexivity.
  - contradiction (n observed_positive).
  - contradiction (observed_negative y).
Defined.
End Flag.
End FlagSquareColors.
