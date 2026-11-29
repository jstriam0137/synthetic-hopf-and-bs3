From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Pushout Coeq.
From HoTT.Spaces Require Import Circle Spheres.
From HoTT.Homotopy Require Import Suspension.
Require Import FlagCells.
Local Open Scope path_scope.

(** The vertices of the subdivided octahedron are its six signed axes,
    twelve edge midpoints and eight face centers. The names v, e and f
    encode these three ranks. A midpoint's first digit is its missing axis.
    The following two digits are signs on the other axes in increasing
    order. The three digits of a face are signs on the three axes. *)
Inductive UnitVertex : Type :=
  | V_v00
  | V_v01
  | V_v10
  | V_v11
  | V_v20
  | V_v21
  | V_e000
  | V_e001
  | V_e010
  | V_e011
  | V_e100
  | V_e101
  | V_e110
  | V_e111
  | V_e200
  | V_e201
  | V_e210
  | V_e211
  | V_f000
  | V_f100
  | V_f010
  | V_f110
  | V_f001
  | V_f101
  | V_f011
  | V_f111.

(** An edge labeled a goes from a corner to a midpoint, b from a midpoint
    to a face center, and c from a corner to a face center. *)
Inductive UnitEdge : Type :=
  | E_a0001
  | E_a0002
  | E_a0011
  | E_a0012
  | E_a0101
  | E_a0102
  | E_a0111
  | E_a0112
  | E_a1000
  | E_a1002
  | E_a1010
  | E_a1012
  | E_a1100
  | E_a1102
  | E_a1110
  | E_a1112
  | E_a2000
  | E_a2001
  | E_a2010
  | E_a2011
  | E_a2100
  | E_a2101
  | E_a2110
  | E_a2111
  | E_b0000
  | E_c0000
  | E_b0001
  | E_c0001
  | E_b0002
  | E_c0002
  | E_b1000
  | E_c1000
  | E_b1001
  | E_c1001
  | E_b1002
  | E_c1002
  | E_b0100
  | E_c0100
  | E_b0101
  | E_c0101
  | E_b0102
  | E_c0102
  | E_b1100
  | E_c1100
  | E_b1101
  | E_c1101
  | E_b1102
  | E_c1102
  | E_b0010
  | E_c0010
  | E_b0011
  | E_c0011
  | E_b0012
  | E_c0012
  | E_b1010
  | E_c1010
  | E_b1011
  | E_c1011
  | E_b1012
  | E_c1012
  | E_b0110
  | E_c0110
  | E_b0111
  | E_c0111
  | E_b0112
  | E_c0112
  | E_b1110
  | E_c1110
  | E_b1111
  | E_c1111
  | E_b1112
  | E_c1112.

(** A chamber label records the three face signs, its missing axis, and
    its corner axis. Omitting t00001 opens the sphere to a disk. *)
Inductive DiskFace : Type :=
  | F_t00002
  | F_t00010
  | F_t00012
  | F_t00020
  | F_t00021
  | F_t10001
  | F_t10002
  | F_t10010
  | F_t10012
  | F_t10020
  | F_t10021
  | F_t01001
  | F_t01002
  | F_t01010
  | F_t01012
  | F_t01020
  | F_t01021
  | F_t11001
  | F_t11002
  | F_t11010
  | F_t11012
  | F_t11020
  | F_t11021
  | F_t00101
  | F_t00102
  | F_t00110
  | F_t00112
  | F_t00120
  | F_t00121
  | F_t10101
  | F_t10102
  | F_t10110
  | F_t10112
  | F_t10120
  | F_t10121
  | F_t01101
  | F_t01102
  | F_t01110
  | F_t01112
  | F_t01120
  | F_t01121
  | F_t11101
  | F_t11102
  | F_t11110
  | F_t11112
  | F_t11120
  | F_t11121.

Definition unit_src (x : UnitEdge) : UnitVertex :=
 match x with
 | E_a0001 => V_v10
 | E_a0002 => V_v20
 | E_a0011 => V_v10
 | E_a0012 => V_v21
 | E_a0101 => V_v11
 | E_a0102 => V_v20
 | E_a0111 => V_v11
 | E_a0112 => V_v21
 | E_a1000 => V_v00
 | E_a1002 => V_v20
 | E_a1010 => V_v00
 | E_a1012 => V_v21
 | E_a1100 => V_v01
 | E_a1102 => V_v20
 | E_a1110 => V_v01
 | E_a1112 => V_v21
 | E_a2000 => V_v00
 | E_a2001 => V_v10
 | E_a2010 => V_v00
 | E_a2011 => V_v11
 | E_a2100 => V_v01
 | E_a2101 => V_v10
 | E_a2110 => V_v01
 | E_a2111 => V_v11
 | E_b0000 => V_e000
 | E_c0000 => V_v00
 | E_b0001 => V_e100
 | E_c0001 => V_v10
 | E_b0002 => V_e200
 | E_c0002 => V_v20
 | E_b1000 => V_e000
 | E_c1000 => V_v01
 | E_b1001 => V_e110
 | E_c1001 => V_v10
 | E_b1002 => V_e210
 | E_c1002 => V_v20
 | E_b0100 => V_e010
 | E_c0100 => V_v00
 | E_b0101 => V_e100
 | E_c0101 => V_v11
 | E_b0102 => V_e201
 | E_c0102 => V_v20
 | E_b1100 => V_e010
 | E_c1100 => V_v01
 | E_b1101 => V_e110
 | E_c1101 => V_v11
 | E_b1102 => V_e211
 | E_c1102 => V_v20
 | E_b0010 => V_e001
 | E_c0010 => V_v00
 | E_b0011 => V_e101
 | E_c0011 => V_v10
 | E_b0012 => V_e200
 | E_c0012 => V_v21
 | E_b1010 => V_e001
 | E_c1010 => V_v01
 | E_b1011 => V_e111
 | E_c1011 => V_v10
 | E_b1012 => V_e210
 | E_c1012 => V_v21
 | E_b0110 => V_e011
 | E_c0110 => V_v00
 | E_b0111 => V_e101
 | E_c0111 => V_v11
 | E_b0112 => V_e201
 | E_c0112 => V_v21
 | E_b1110 => V_e011
 | E_c1110 => V_v01
 | E_b1111 => V_e111
 | E_c1111 => V_v11
 | E_b1112 => V_e211
 | E_c1112 => V_v21
 end.

Definition unit_tgt (x : UnitEdge) : UnitVertex :=
 match x with
 | E_a0001 => V_e000
 | E_a0002 => V_e000
 | E_a0011 => V_e001
 | E_a0012 => V_e001
 | E_a0101 => V_e010
 | E_a0102 => V_e010
 | E_a0111 => V_e011
 | E_a0112 => V_e011
 | E_a1000 => V_e100
 | E_a1002 => V_e100
 | E_a1010 => V_e101
 | E_a1012 => V_e101
 | E_a1100 => V_e110
 | E_a1102 => V_e110
 | E_a1110 => V_e111
 | E_a1112 => V_e111
 | E_a2000 => V_e200
 | E_a2001 => V_e200
 | E_a2010 => V_e201
 | E_a2011 => V_e201
 | E_a2100 => V_e210
 | E_a2101 => V_e210
 | E_a2110 => V_e211
 | E_a2111 => V_e211
 | E_b0000 => V_f000
 | E_c0000 => V_f000
 | E_b0001 => V_f000
 | E_c0001 => V_f000
 | E_b0002 => V_f000
 | E_c0002 => V_f000
 | E_b1000 => V_f100
 | E_c1000 => V_f100
 | E_b1001 => V_f100
 | E_c1001 => V_f100
 | E_b1002 => V_f100
 | E_c1002 => V_f100
 | E_b0100 => V_f010
 | E_c0100 => V_f010
 | E_b0101 => V_f010
 | E_c0101 => V_f010
 | E_b0102 => V_f010
 | E_c0102 => V_f010
 | E_b1100 => V_f110
 | E_c1100 => V_f110
 | E_b1101 => V_f110
 | E_c1101 => V_f110
 | E_b1102 => V_f110
 | E_c1102 => V_f110
 | E_b0010 => V_f001
 | E_c0010 => V_f001
 | E_b0011 => V_f001
 | E_c0011 => V_f001
 | E_b0012 => V_f001
 | E_c0012 => V_f001
 | E_b1010 => V_f101
 | E_c1010 => V_f101
 | E_b1011 => V_f101
 | E_c1011 => V_f101
 | E_b1012 => V_f101
 | E_c1012 => V_f101
 | E_b0110 => V_f011
 | E_c0110 => V_f011
 | E_b0111 => V_f011
 | E_c0111 => V_f011
 | E_b0112 => V_f011
 | E_c0112 => V_f011
 | E_b1110 => V_f111
 | E_c1110 => V_f111
 | E_b1111 => V_f111
 | E_c1111 => V_f111
 | E_b1112 => V_f111
 | E_c1112 => V_f111
 end.

Definition disk_first (x : DiskFace) : UnitEdge :=
 match x with
 | F_t00002 => E_a0002
 | F_t00010 => E_a1000
 | F_t00012 => E_a1002
 | F_t00020 => E_a2000
 | F_t00021 => E_a2001
 | F_t10001 => E_a0001
 | F_t10002 => E_a0002
 | F_t10010 => E_a1100
 | F_t10012 => E_a1102
 | F_t10020 => E_a2100
 | F_t10021 => E_a2101
 | F_t01001 => E_a0101
 | F_t01002 => E_a0102
 | F_t01010 => E_a1000
 | F_t01012 => E_a1002
 | F_t01020 => E_a2010
 | F_t01021 => E_a2011
 | F_t11001 => E_a0101
 | F_t11002 => E_a0102
 | F_t11010 => E_a1100
 | F_t11012 => E_a1102
 | F_t11020 => E_a2110
 | F_t11021 => E_a2111
 | F_t00101 => E_a0011
 | F_t00102 => E_a0012
 | F_t00110 => E_a1010
 | F_t00112 => E_a1012
 | F_t00120 => E_a2000
 | F_t00121 => E_a2001
 | F_t10101 => E_a0011
 | F_t10102 => E_a0012
 | F_t10110 => E_a1110
 | F_t10112 => E_a1112
 | F_t10120 => E_a2100
 | F_t10121 => E_a2101
 | F_t01101 => E_a0111
 | F_t01102 => E_a0112
 | F_t01110 => E_a1010
 | F_t01112 => E_a1012
 | F_t01120 => E_a2010
 | F_t01121 => E_a2011
 | F_t11101 => E_a0111
 | F_t11102 => E_a0112
 | F_t11110 => E_a1110
 | F_t11112 => E_a1112
 | F_t11120 => E_a2110
 | F_t11121 => E_a2111
 end.

Definition disk_last (x : DiskFace) : UnitEdge :=
 match x with
 | F_t00002 => E_b0000
 | F_t00010 => E_b0001
 | F_t00012 => E_b0001
 | F_t00020 => E_b0002
 | F_t00021 => E_b0002
 | F_t10001 => E_b1000
 | F_t10002 => E_b1000
 | F_t10010 => E_b1001
 | F_t10012 => E_b1001
 | F_t10020 => E_b1002
 | F_t10021 => E_b1002
 | F_t01001 => E_b0100
 | F_t01002 => E_b0100
 | F_t01010 => E_b0101
 | F_t01012 => E_b0101
 | F_t01020 => E_b0102
 | F_t01021 => E_b0102
 | F_t11001 => E_b1100
 | F_t11002 => E_b1100
 | F_t11010 => E_b1101
 | F_t11012 => E_b1101
 | F_t11020 => E_b1102
 | F_t11021 => E_b1102
 | F_t00101 => E_b0010
 | F_t00102 => E_b0010
 | F_t00110 => E_b0011
 | F_t00112 => E_b0011
 | F_t00120 => E_b0012
 | F_t00121 => E_b0012
 | F_t10101 => E_b1010
 | F_t10102 => E_b1010
 | F_t10110 => E_b1011
 | F_t10112 => E_b1011
 | F_t10120 => E_b1012
 | F_t10121 => E_b1012
 | F_t01101 => E_b0110
 | F_t01102 => E_b0110
 | F_t01110 => E_b0111
 | F_t01112 => E_b0111
 | F_t01120 => E_b0112
 | F_t01121 => E_b0112
 | F_t11101 => E_b1110
 | F_t11102 => E_b1110
 | F_t11110 => E_b1111
 | F_t11112 => E_b1111
 | F_t11120 => E_b1112
 | F_t11121 => E_b1112
 end.

Definition disk_long (x : DiskFace) : UnitEdge :=
 match x with
 | F_t00002 => E_c0002
 | F_t00010 => E_c0000
 | F_t00012 => E_c0002
 | F_t00020 => E_c0000
 | F_t00021 => E_c0001
 | F_t10001 => E_c1001
 | F_t10002 => E_c1002
 | F_t10010 => E_c1000
 | F_t10012 => E_c1002
 | F_t10020 => E_c1000
 | F_t10021 => E_c1001
 | F_t01001 => E_c0101
 | F_t01002 => E_c0102
 | F_t01010 => E_c0100
 | F_t01012 => E_c0102
 | F_t01020 => E_c0100
 | F_t01021 => E_c0101
 | F_t11001 => E_c1101
 | F_t11002 => E_c1102
 | F_t11010 => E_c1100
 | F_t11012 => E_c1102
 | F_t11020 => E_c1100
 | F_t11021 => E_c1101
 | F_t00101 => E_c0011
 | F_t00102 => E_c0012
 | F_t00110 => E_c0010
 | F_t00112 => E_c0012
 | F_t00120 => E_c0010
 | F_t00121 => E_c0011
 | F_t10101 => E_c1011
 | F_t10102 => E_c1012
 | F_t10110 => E_c1010
 | F_t10112 => E_c1012
 | F_t10120 => E_c1010
 | F_t10121 => E_c1011
 | F_t01101 => E_c0111
 | F_t01102 => E_c0112
 | F_t01110 => E_c0110
 | F_t01112 => E_c0112
 | F_t01120 => E_c0110
 | F_t01121 => E_c0111
 | F_t11101 => E_c1111
 | F_t11102 => E_c1112
 | F_t11110 => E_c1110
 | F_t11112 => E_c1112
 | F_t11120 => E_c1110
 | F_t11121 => E_c1111
 end.

Definition disk_presentation : FlagPresentation.
Proof.
 refine (Build_FlagPresentation UnitVertex UnitEdge unit_src unit_tgt DiskFace disk_first disk_last disk_long _ _ _); intros []; reflexivity.
Defined.
(** These finite elimination principles present a dependent function by
    its values in constructor order. Their inverses use function extensionality. *)
Local Definition vertex_functions `{Funext} (P : UnitVertex -> Type) (Q : (forall i,P i) -> Type)
  (cases : forall (x0 : P V_v00) (x1 : P V_v01) (x2 : P V_v10) (x3 : P V_v11) (x4 : P V_v20) (x5 : P V_v21) (x6 : P V_e000) (x7 : P V_e001) (x8 : P V_e010) (x9 : P V_e011) (x10 : P V_e100) (x11 : P V_e101) (x12 : P V_e110) (x13 : P V_e111) (x14 : P V_e200) (x15 : P V_e201) (x16 : P V_e210) (x17 : P V_e211) (x18 : P V_f000) (x19 : P V_f100) (x20 : P V_f010) (x21 : P V_f110) (x22 : P V_f001) (x23 : P V_f101) (x24 : P V_f011) (x25 : P V_f111), Q (fun i => match i as j return P j with
        | V_v00 => x0
        | V_v01 => x1
        | V_v10 => x2
        | V_v11 => x3
        | V_v20 => x4
        | V_v21 => x5
        | V_e000 => x6
        | V_e001 => x7
        | V_e010 => x8
        | V_e011 => x9
        | V_e100 => x10
        | V_e101 => x11
        | V_e110 => x12
        | V_e111 => x13
        | V_e200 => x14
        | V_e201 => x15
        | V_e210 => x16
        | V_e211 => x17
        | V_f000 => x18
        | V_f100 => x19
        | V_f010 => x20
        | V_f110 => x21
        | V_f001 => x22
        | V_f101 => x23
        | V_f011 => x24
        | V_f111 => x25 end)) : forall f, Q f.
Proof.
  intro f. refine (transport Q _ (cases (f V_v00) (f V_v01) (f V_v10) (f V_v11) (f V_v20) (f V_v21) (f V_e000) (f V_e001) (f V_e010) (f V_e011) (f V_e100) (f V_e101) (f V_e110) (f V_e111) (f V_e200) (f V_e201) (f V_e210) (f V_e211) (f V_f000) (f V_f100) (f V_f010) (f V_f110) (f V_f001) (f V_f101) (f V_f011) (f V_f111))).
  apply path_forall. intros []; reflexivity.
Defined.
Local Definition edge_functions `{Funext} (P : UnitEdge -> Type) (Q : (forall i,P i) -> Type)
  (cases : forall (x0 : P E_a0001) (x1 : P E_a0002) (x2 : P E_a0011) (x3 : P E_a0012) (x4 : P E_a0101) (x5 : P E_a0102) (x6 : P E_a0111) (x7 : P E_a0112) (x8 : P E_a1000) (x9 : P E_a1002) (x10 : P E_a1010) (x11 : P E_a1012) (x12 : P E_a1100) (x13 : P E_a1102) (x14 : P E_a1110) (x15 : P E_a1112) (x16 : P E_a2000) (x17 : P E_a2001) (x18 : P E_a2010) (x19 : P E_a2011) (x20 : P E_a2100) (x21 : P E_a2101) (x22 : P E_a2110) (x23 : P E_a2111) (x24 : P E_b0000) (x25 : P E_c0000) (x26 : P E_b0001) (x27 : P E_c0001) (x28 : P E_b0002) (x29 : P E_c0002) (x30 : P E_b1000) (x31 : P E_c1000) (x32 : P E_b1001) (x33 : P E_c1001) (x34 : P E_b1002) (x35 : P E_c1002) (x36 : P E_b0100) (x37 : P E_c0100) (x38 : P E_b0101) (x39 : P E_c0101) (x40 : P E_b0102) (x41 : P E_c0102) (x42 : P E_b1100) (x43 : P E_c1100) (x44 : P E_b1101) (x45 : P E_c1101) (x46 : P E_b1102) (x47 : P E_c1102) (x48 : P E_b0010) (x49 : P E_c0010) (x50 : P E_b0011) (x51 : P E_c0011) (x52 : P E_b0012) (x53 : P E_c0012) (x54 : P E_b1010) (x55 : P E_c1010) (x56 : P E_b1011) (x57 : P E_c1011) (x58 : P E_b1012) (x59 : P E_c1012) (x60 : P E_b0110) (x61 : P E_c0110) (x62 : P E_b0111) (x63 : P E_c0111) (x64 : P E_b0112) (x65 : P E_c0112) (x66 : P E_b1110) (x67 : P E_c1110) (x68 : P E_b1111) (x69 : P E_c1111) (x70 : P E_b1112) (x71 : P E_c1112), Q (fun i => match i as j return P j with
        | E_a0001 => x0
        | E_a0002 => x1
        | E_a0011 => x2
        | E_a0012 => x3
        | E_a0101 => x4
        | E_a0102 => x5
        | E_a0111 => x6
        | E_a0112 => x7
        | E_a1000 => x8
        | E_a1002 => x9
        | E_a1010 => x10
        | E_a1012 => x11
        | E_a1100 => x12
        | E_a1102 => x13
        | E_a1110 => x14
        | E_a1112 => x15
        | E_a2000 => x16
        | E_a2001 => x17
        | E_a2010 => x18
        | E_a2011 => x19
        | E_a2100 => x20
        | E_a2101 => x21
        | E_a2110 => x22
        | E_a2111 => x23
        | E_b0000 => x24
        | E_c0000 => x25
        | E_b0001 => x26
        | E_c0001 => x27
        | E_b0002 => x28
        | E_c0002 => x29
        | E_b1000 => x30
        | E_c1000 => x31
        | E_b1001 => x32
        | E_c1001 => x33
        | E_b1002 => x34
        | E_c1002 => x35
        | E_b0100 => x36
        | E_c0100 => x37
        | E_b0101 => x38
        | E_c0101 => x39
        | E_b0102 => x40
        | E_c0102 => x41
        | E_b1100 => x42
        | E_c1100 => x43
        | E_b1101 => x44
        | E_c1101 => x45
        | E_b1102 => x46
        | E_c1102 => x47
        | E_b0010 => x48
        | E_c0010 => x49
        | E_b0011 => x50
        | E_c0011 => x51
        | E_b0012 => x52
        | E_c0012 => x53
        | E_b1010 => x54
        | E_c1010 => x55
        | E_b1011 => x56
        | E_c1011 => x57
        | E_b1012 => x58
        | E_c1012 => x59
        | E_b0110 => x60
        | E_c0110 => x61
        | E_b0111 => x62
        | E_c0111 => x63
        | E_b0112 => x64
        | E_c0112 => x65
        | E_b1110 => x66
        | E_c1110 => x67
        | E_b1111 => x68
        | E_c1111 => x69
        | E_b1112 => x70
        | E_c1112 => x71 end)) : forall f, Q f.
Proof.
  intro f. refine (transport Q _ (cases (f E_a0001) (f E_a0002) (f E_a0011) (f E_a0012) (f E_a0101) (f E_a0102) (f E_a0111) (f E_a0112) (f E_a1000) (f E_a1002) (f E_a1010) (f E_a1012) (f E_a1100) (f E_a1102) (f E_a1110) (f E_a1112) (f E_a2000) (f E_a2001) (f E_a2010) (f E_a2011) (f E_a2100) (f E_a2101) (f E_a2110) (f E_a2111) (f E_b0000) (f E_c0000) (f E_b0001) (f E_c0001) (f E_b0002) (f E_c0002) (f E_b1000) (f E_c1000) (f E_b1001) (f E_c1001) (f E_b1002) (f E_c1002) (f E_b0100) (f E_c0100) (f E_b0101) (f E_c0101) (f E_b0102) (f E_c0102) (f E_b1100) (f E_c1100) (f E_b1101) (f E_c1101) (f E_b1102) (f E_c1102) (f E_b0010) (f E_c0010) (f E_b0011) (f E_c0011) (f E_b0012) (f E_c0012) (f E_b1010) (f E_c1010) (f E_b1011) (f E_c1011) (f E_b1012) (f E_c1012) (f E_b0110) (f E_c0110) (f E_b0111) (f E_c0111) (f E_b0112) (f E_c0112) (f E_b1110) (f E_c1110) (f E_b1111) (f E_c1111) (f E_b1112) (f E_c1112))).
  apply path_forall. intros []; reflexivity.
Defined.
Local Definition face_functions `{Funext} (P : DiskFace -> Type) (Q : (forall i,P i) -> Type)
  (cases : forall (x0 : P F_t00002) (x1 : P F_t00010) (x2 : P F_t00012) (x3 : P F_t00020) (x4 : P F_t00021) (x5 : P F_t10001) (x6 : P F_t10002) (x7 : P F_t10010) (x8 : P F_t10012) (x9 : P F_t10020) (x10 : P F_t10021) (x11 : P F_t01001) (x12 : P F_t01002) (x13 : P F_t01010) (x14 : P F_t01012) (x15 : P F_t01020) (x16 : P F_t01021) (x17 : P F_t11001) (x18 : P F_t11002) (x19 : P F_t11010) (x20 : P F_t11012) (x21 : P F_t11020) (x22 : P F_t11021) (x23 : P F_t00101) (x24 : P F_t00102) (x25 : P F_t00110) (x26 : P F_t00112) (x27 : P F_t00120) (x28 : P F_t00121) (x29 : P F_t10101) (x30 : P F_t10102) (x31 : P F_t10110) (x32 : P F_t10112) (x33 : P F_t10120) (x34 : P F_t10121) (x35 : P F_t01101) (x36 : P F_t01102) (x37 : P F_t01110) (x38 : P F_t01112) (x39 : P F_t01120) (x40 : P F_t01121) (x41 : P F_t11101) (x42 : P F_t11102) (x43 : P F_t11110) (x44 : P F_t11112) (x45 : P F_t11120) (x46 : P F_t11121), Q (fun i => match i as j return P j with
        | F_t00002 => x0
        | F_t00010 => x1
        | F_t00012 => x2
        | F_t00020 => x3
        | F_t00021 => x4
        | F_t10001 => x5
        | F_t10002 => x6
        | F_t10010 => x7
        | F_t10012 => x8
        | F_t10020 => x9
        | F_t10021 => x10
        | F_t01001 => x11
        | F_t01002 => x12
        | F_t01010 => x13
        | F_t01012 => x14
        | F_t01020 => x15
        | F_t01021 => x16
        | F_t11001 => x17
        | F_t11002 => x18
        | F_t11010 => x19
        | F_t11012 => x20
        | F_t11020 => x21
        | F_t11021 => x22
        | F_t00101 => x23
        | F_t00102 => x24
        | F_t00110 => x25
        | F_t00112 => x26
        | F_t00120 => x27
        | F_t00121 => x28
        | F_t10101 => x29
        | F_t10102 => x30
        | F_t10110 => x31
        | F_t10112 => x32
        | F_t10120 => x33
        | F_t10121 => x34
        | F_t01101 => x35
        | F_t01102 => x36
        | F_t01110 => x37
        | F_t01112 => x38
        | F_t01120 => x39
        | F_t01121 => x40
        | F_t11101 => x41
        | F_t11102 => x42
        | F_t11110 => x43
        | F_t11112 => x44
        | F_t11120 => x45
        | F_t11121 => x46 end)) : forall f, Q f.
Proof.
  intro f. refine (transport Q _ (cases (f F_t00002) (f F_t00010) (f F_t00012) (f F_t00020) (f F_t00021) (f F_t10001) (f F_t10002) (f F_t10010) (f F_t10012) (f F_t10020) (f F_t10021) (f F_t01001) (f F_t01002) (f F_t01010) (f F_t01012) (f F_t01020) (f F_t01021) (f F_t11001) (f F_t11002) (f F_t11010) (f F_t11012) (f F_t11020) (f F_t11021) (f F_t00101) (f F_t00102) (f F_t00110) (f F_t00112) (f F_t00120) (f F_t00121) (f F_t10101) (f F_t10102) (f F_t10110) (f F_t10112) (f F_t10120) (f F_t10121) (f F_t01101) (f F_t01102) (f F_t01110) (f F_t01112) (f F_t01120) (f F_t01121) (f F_t11101) (f F_t11102) (f F_t11110) (f F_t11112) (f F_t11120) (f F_t11121))).
  apply path_forall. intros []; reflexivity.
Defined.

Local Definition unit_labels {Y : Type} (y:Y) : flag_cells disk_presentation Y.
Proof.
  exists (fun i => match i as j return Y with
   | V_v00 => y | V_v01 => y | V_v10 => y | V_v11 => y | V_v20 => y | V_v21 => y | V_e000 => y | V_e001 => y | V_e010 => y | V_e011 => y | V_e100 => y | V_e101 => y | V_e110 => y | V_e111 => y | V_e200 => y | V_e201 => y | V_e210 => y | V_e211 => y | V_f000 => y | V_f100 => y | V_f010 => y | V_f110 => y | V_f001 => y | V_f101 => y | V_f011 => y | V_f111 => y end).
  unshelve eexists.
  - intros []; reflexivity.
  - intros []; reflexivity.
Defined.

(** A spanning tree identifies the 26 vertex labels. The 47 complementary
    edges form a tree in the dual graph, rooted at the missing chamber.
    Starting at its leaves eliminates one edge and its triangle witness
    at each step. The resulting labeling is determined by the root vertex. *)
Local Definition disk_cells_contract `{Funext} (Y : Type) (c : flag_cells disk_presentation Y) : c = unit_labels (c.1 V_v00).
Proof.
 destruct c as [v [e t]]. revert t. revert e. revert v.
 snapply vertex_functions. intros xv00 xv01 xv10 xv11 xv20 xv21 xe000 xe001 xe010 xe011 xe100 xe101 xe110 xe111 xe200 xe201 xe210 xe211 xf000 xf100 xf010 xf110 xf001 xf101 xf011 xf111.
 snapply edge_functions. intros pa0001 pa0002 pa0011 pa0012 pa0101 pa0102 pa0111 pa0112 pa1000 pa1002 pa1010 pa1012 pa1100 pa1102 pa1110 pa1112 pa2000 pa2001 pa2010 pa2011 pa2100 pa2101 pa2110 pa2111 pb0000 pc0000 pb0001 pc0001 pb0002 pc0002 pb1000 pc1000 pb1001 pc1001 pb1002 pc1002 pb0100 pc0100 pb0101 pc0101 pb0102 pc0102 pb1100 pc1100 pb1101 pc1101 pb1102 pc1102 pb0010 pc0010 pb0011 pc0011 pb0012 pc0012 pb1010 pc1010 pb1011 pc1011 pb1012 pc1012 pb0110 pc0110 pb0111 pc0111 pb0112 pc0112 pb1110 pc1110 pb1111 pc1111 pb1112 pc1112.
 snapply face_functions. intros qt00002 qt00010 qt00012 qt00020 qt00021 qt10001 qt10002 qt10010 qt10012 qt10020 qt10021 qt01001 qt01002 qt01010 qt01012 qt01020 qt01021 qt11001 qt11002 qt11010 qt11012 qt11020 qt11021 qt00101 qt00102 qt00110 qt00112 qt00120 qt00121 qt10101 qt10102 qt10110 qt10112 qt10120 qt10121 qt01101 qt01102 qt01110 qt01112 qt01120 qt01121 qt11101 qt11102 qt11110 qt11112 qt11120 qt11121.
 change (xv10 = xe000) in pa0001.
 change (xv20 = xe000) in pa0002.
 change (xv10 = xe001) in pa0011.
 change (xv21 = xe001) in pa0012.
 change (xv11 = xe010) in pa0101.
 change (xv20 = xe010) in pa0102.
 change (xv11 = xe011) in pa0111.
 change (xv21 = xe011) in pa0112.
 change (xv00 = xe100) in pa1000.
 change (xv20 = xe100) in pa1002.
 change (xv00 = xe101) in pa1010.
 change (xv21 = xe101) in pa1012.
 change (xv01 = xe110) in pa1100.
 change (xv20 = xe110) in pa1102.
 change (xv01 = xe111) in pa1110.
 change (xv21 = xe111) in pa1112.
 change (xv00 = xe200) in pa2000.
 change (xv10 = xe200) in pa2001.
 change (xv00 = xe201) in pa2010.
 change (xv11 = xe201) in pa2011.
 change (xv01 = xe210) in pa2100.
 change (xv10 = xe210) in pa2101.
 change (xv01 = xe211) in pa2110.
 change (xv11 = xe211) in pa2111.
 change (xe000 = xf000) in pb0000.
 change (xv00 = xf000) in pc0000.
 change (xe100 = xf000) in pb0001.
 change (xv10 = xf000) in pc0001.
 change (xe200 = xf000) in pb0002.
 change (xv20 = xf000) in pc0002.
 change (xe000 = xf100) in pb1000.
 change (xv01 = xf100) in pc1000.
 change (xe110 = xf100) in pb1001.
 change (xv10 = xf100) in pc1001.
 change (xe210 = xf100) in pb1002.
 change (xv20 = xf100) in pc1002.
 change (xe010 = xf010) in pb0100.
 change (xv00 = xf010) in pc0100.
 change (xe100 = xf010) in pb0101.
 change (xv11 = xf010) in pc0101.
 change (xe201 = xf010) in pb0102.
 change (xv20 = xf010) in pc0102.
 change (xe010 = xf110) in pb1100.
 change (xv01 = xf110) in pc1100.
 change (xe110 = xf110) in pb1101.
 change (xv11 = xf110) in pc1101.
 change (xe211 = xf110) in pb1102.
 change (xv20 = xf110) in pc1102.
 change (xe001 = xf001) in pb0010.
 change (xv00 = xf001) in pc0010.
 change (xe101 = xf001) in pb0011.
 change (xv10 = xf001) in pc0011.
 change (xe200 = xf001) in pb0012.
 change (xv21 = xf001) in pc0012.
 change (xe001 = xf101) in pb1010.
 change (xv01 = xf101) in pc1010.
 change (xe111 = xf101) in pb1011.
 change (xv10 = xf101) in pc1011.
 change (xe210 = xf101) in pb1012.
 change (xv21 = xf101) in pc1012.
 change (xe011 = xf011) in pb0110.
 change (xv00 = xf011) in pc0110.
 change (xe101 = xf011) in pb0111.
 change (xv11 = xf011) in pc0111.
 change (xe201 = xf011) in pb0112.
 change (xv21 = xf011) in pc0112.
 change (xe011 = xf111) in pb1110.
 change (xv01 = xf111) in pc1110.
 change (xe111 = xf111) in pb1111.
 change (xv11 = xf111) in pc1111.
 change (xe211 = xf111) in pb1112.
 change (xv21 = xf111) in pc1112.
 change (FlagCells.triangle_relation pa0002 pb0000 pc0002) in qt00002.
 change (FlagCells.triangle_relation pa1000 pb0001 pc0000) in qt00010.
 change (FlagCells.triangle_relation pa1002 pb0001 pc0002) in qt00012.
 change (FlagCells.triangle_relation pa2000 pb0002 pc0000) in qt00020.
 change (FlagCells.triangle_relation pa2001 pb0002 pc0001) in qt00021.
 change (FlagCells.triangle_relation pa0001 pb1000 pc1001) in qt10001.
 change (FlagCells.triangle_relation pa0002 pb1000 pc1002) in qt10002.
 change (FlagCells.triangle_relation pa1100 pb1001 pc1000) in qt10010.
 change (FlagCells.triangle_relation pa1102 pb1001 pc1002) in qt10012.
 change (FlagCells.triangle_relation pa2100 pb1002 pc1000) in qt10020.
 change (FlagCells.triangle_relation pa2101 pb1002 pc1001) in qt10021.
 change (FlagCells.triangle_relation pa0101 pb0100 pc0101) in qt01001.
 change (FlagCells.triangle_relation pa0102 pb0100 pc0102) in qt01002.
 change (FlagCells.triangle_relation pa1000 pb0101 pc0100) in qt01010.
 change (FlagCells.triangle_relation pa1002 pb0101 pc0102) in qt01012.
 change (FlagCells.triangle_relation pa2010 pb0102 pc0100) in qt01020.
 change (FlagCells.triangle_relation pa2011 pb0102 pc0101) in qt01021.
 change (FlagCells.triangle_relation pa0101 pb1100 pc1101) in qt11001.
 change (FlagCells.triangle_relation pa0102 pb1100 pc1102) in qt11002.
 change (FlagCells.triangle_relation pa1100 pb1101 pc1100) in qt11010.
 change (FlagCells.triangle_relation pa1102 pb1101 pc1102) in qt11012.
 change (FlagCells.triangle_relation pa2110 pb1102 pc1100) in qt11020.
 change (FlagCells.triangle_relation pa2111 pb1102 pc1101) in qt11021.
 change (FlagCells.triangle_relation pa0011 pb0010 pc0011) in qt00101.
 change (FlagCells.triangle_relation pa0012 pb0010 pc0012) in qt00102.
 change (FlagCells.triangle_relation pa1010 pb0011 pc0010) in qt00110.
 change (FlagCells.triangle_relation pa1012 pb0011 pc0012) in qt00112.
 change (FlagCells.triangle_relation pa2000 pb0012 pc0010) in qt00120.
 change (FlagCells.triangle_relation pa2001 pb0012 pc0011) in qt00121.
 change (FlagCells.triangle_relation pa0011 pb1010 pc1011) in qt10101.
 change (FlagCells.triangle_relation pa0012 pb1010 pc1012) in qt10102.
 change (FlagCells.triangle_relation pa1110 pb1011 pc1010) in qt10110.
 change (FlagCells.triangle_relation pa1112 pb1011 pc1012) in qt10112.
 change (FlagCells.triangle_relation pa2100 pb1012 pc1010) in qt10120.
 change (FlagCells.triangle_relation pa2101 pb1012 pc1011) in qt10121.
 change (FlagCells.triangle_relation pa0111 pb0110 pc0111) in qt01101.
 change (FlagCells.triangle_relation pa0112 pb0110 pc0112) in qt01102.
 change (FlagCells.triangle_relation pa1010 pb0111 pc0110) in qt01110.
 change (FlagCells.triangle_relation pa1012 pb0111 pc0112) in qt01112.
 change (FlagCells.triangle_relation pa2010 pb0112 pc0110) in qt01120.
 change (FlagCells.triangle_relation pa2011 pb0112 pc0111) in qt01121.
 change (FlagCells.triangle_relation pa0111 pb1110 pc1111) in qt11101.
 change (FlagCells.triangle_relation pa0112 pb1110 pc1112) in qt11102.
 change (FlagCells.triangle_relation pa1110 pb1111 pc1110) in qt11110.
 change (FlagCells.triangle_relation pa1112 pb1111 pc1112) in qt11112.
 change (FlagCells.triangle_relation pa2110 pb1112 pc1110) in qt11120.
 change (FlagCells.triangle_relation pa2111 pb1112 pc1111) in qt11121.
 destruct pa1000.
 destruct pa1002.
 destruct pa0002.
 destruct pa0001.
 destruct pa0011.
 destruct pa0012.
 destruct pa0102.
 destruct pa0101.
 destruct pa0111.
 destruct pa1010.
 destruct pa1102.
 destruct pa1100.
 destruct pa1110.
 destruct pa2000.
 destruct pa2010.
 destruct pa2100.
 destruct pa2110.
 destruct pb0000.
 destruct pb1000.
 destruct pb0100.
 destruct pb1100.
 destruct pb0010.
 destruct pb1010.
 destruct pb0110.
 destruct pb1110.
 move qt01002 before pc0102. revert dependent pc0102. snapply (erase_triangle_edge (inr tt)). intro qt01012.
 move qt01012 before pb0101. revert dependent pb0101. snapply (erase_triangle_edge (inl false)). intro qt01010.
 move qt01010 before pc0100. revert dependent pc0100. snapply (erase_triangle_edge (inr tt)). intro qt01020.
 move qt01020 before pb0102. revert dependent pb0102. snapply (erase_triangle_edge (inl false)). intro qt01021.
 move qt01001 before pc0101. revert dependent pc0101. snapply (erase_triangle_edge (inr tt)). intro qt01021.
 move qt01021 before pa2011. revert dependent pa2011. snapply (erase_triangle_edge (inl true)). intro qt01121.
 move qt01101 before pc0111. revert dependent pc0111. snapply (erase_triangle_edge (inr tt)). intro qt01121.
 move qt01121 before pb0112. revert dependent pb0112. snapply (erase_triangle_edge (inl false)). intro qt01120.
 move qt01120 before pc0110. revert dependent pc0110. snapply (erase_triangle_edge (inr tt)). intro qt01110.
 move qt01110 before pb0111. revert dependent pb0111. snapply (erase_triangle_edge (inl false)). intro qt01112.
 move qt10002 before pc1002. revert dependent pc1002. snapply (erase_triangle_edge (inr tt)). intro qt10012.
 move qt10012 before pb1001. revert dependent pb1001. snapply (erase_triangle_edge (inl false)). intro qt10010.
 move qt10010 before pc1000. revert dependent pc1000. snapply (erase_triangle_edge (inr tt)). intro qt10020.
 move qt10020 before pb1002. revert dependent pb1002. snapply (erase_triangle_edge (inl false)). intro qt10021.
 move qt10001 before pc1001. revert dependent pc1001. snapply (erase_triangle_edge (inr tt)). intro qt10021.
 move qt10021 before pa2101. revert dependent pa2101. snapply (erase_triangle_edge (inl true)). intro qt10121.
 move qt10101 before pc1011. revert dependent pc1011. snapply (erase_triangle_edge (inr tt)). intro qt10121.
 move qt10121 before pb1012. revert dependent pb1012. snapply (erase_triangle_edge (inl false)). intro qt10120.
 move qt10120 before pc1010. revert dependent pc1010. snapply (erase_triangle_edge (inr tt)). intro qt10110.
 move qt10110 before pb1011. revert dependent pb1011. snapply (erase_triangle_edge (inl false)). intro qt10112.
 move qt10102 before pc1012. revert dependent pc1012. snapply (erase_triangle_edge (inr tt)). intro qt10112.
 move qt10112 before pa1112. revert dependent pa1112. snapply (erase_triangle_edge (inl true)). intro qt11112.
 move qt11002 before pc1102. revert dependent pc1102. snapply (erase_triangle_edge (inr tt)). intro qt11012.
 move qt11012 before pb1101. revert dependent pb1101. snapply (erase_triangle_edge (inl false)). intro qt11010.
 move qt11010 before pc1100. revert dependent pc1100. snapply (erase_triangle_edge (inr tt)). intro qt11020.
 move qt11020 before pb1102. revert dependent pb1102. snapply (erase_triangle_edge (inl false)). intro qt11021.
 move qt11001 before pc1101. revert dependent pc1101. snapply (erase_triangle_edge (inr tt)). intro qt11021.
 move qt11021 before pa2111. revert dependent pa2111. snapply (erase_triangle_edge (inl true)). intro qt11121.
 move qt11101 before pc1111. revert dependent pc1111. snapply (erase_triangle_edge (inr tt)). intro qt11121.
 move qt11121 before pb1112. revert dependent pb1112. snapply (erase_triangle_edge (inl false)). intro qt11120.
 move qt11120 before pc1110. revert dependent pc1110. snapply (erase_triangle_edge (inr tt)). intro qt11110.
 move qt11110 before pb1111. revert dependent pb1111. snapply (erase_triangle_edge (inl false)). intro qt11112.
 move qt11112 before pc1112. revert dependent pc1112. snapply (erase_triangle_edge (inr tt)). intro qt11102.
 move qt11102 before pa0112. revert dependent pa0112. snapply (erase_triangle_edge (inl true)). intro qt01102.
 move qt01102 before pc0112. revert dependent pc0112. snapply (erase_triangle_edge (inr tt)). intro qt01112.
 move qt01112 before pa1012. revert dependent pa1012. snapply (erase_triangle_edge (inl true)). intro qt00112.
 move qt00102 before pc0012. revert dependent pc0012. snapply (erase_triangle_edge (inr tt)). intro qt00112.
 move qt00112 before pb0011. revert dependent pb0011. snapply (erase_triangle_edge (inl false)). intro qt00110.
 move qt00110 before pc0010. revert dependent pc0010. snapply (erase_triangle_edge (inr tt)). intro qt00120.
 move qt00120 before pb0012. revert dependent pb0012. snapply (erase_triangle_edge (inl false)). intro qt00121.
 move qt00101 before pc0011. revert dependent pc0011. snapply (erase_triangle_edge (inr tt)). intro qt00121.
 move qt00121 before pa2001. revert dependent pa2001. snapply (erase_triangle_edge (inl true)). intro qt00021.
 move qt00002 before pc0002. revert dependent pc0002. snapply (erase_triangle_edge (inr tt)). intro qt00012.
 move qt00012 before pb0001. revert dependent pb0001. snapply (erase_triangle_edge (inl false)). intro qt00010.
 move qt00010 before pc0000. revert dependent pc0000. snapply (erase_triangle_edge (inr tt)). intro qt00020.
 move qt00020 before pb0002. revert dependent pb0002. snapply (erase_triangle_edge (inl false)). intro qt00021.
 move qt00021 before pc0001. revert dependent pc0001. snapply (erase_triangle_edge (inr tt)).
 reflexivity.
Qed.

(** Apply the labeling calculation to the identity and the constant map
    at the root. Their equality contracts the geometric realization. *)
Definition flag_disk_contr `{Funext} : Contr (flag_realization disk_presentation).
Proof.
  pose (root := @pushl _ _ _ (FlagCells.boundary_loop disk_presentation) (@fst DiskFace Circle) (coeq V_v00)).
  refine (Build_Contr _ root _).
  assert (p : const root = idmap).
  { apply (equiv_inj (flag_cells_equiv disk_presentation _)).
    exact (disk_cells_contract _ (flag_cells_equiv disk_presentation _ (const root)) @
      (disk_cells_contract _ (flag_cells_equiv disk_presentation _ idmap))^). }
  exact (ap10 p).
Qed.

(** Reattach the omitted chamber. Its boundary is a circle, and both
    pieces in the attaching pushout are now contractible. *)
Definition full_presentation : FlagPresentation.
Proof.
  refine (Build_FlagPresentation UnitVertex UnitEdge unit_src unit_tgt (DiskFace+Unit)
    (fun q => match q with inl d => disk_first d | inr _ => E_a0001 end)
    (fun q => match q with inl d => disk_last d | inr _ => E_b0000 end)
    (fun q => match q with inl d => disk_long d | inr _ => E_c0001 end) _ _ _).
  - intros [d|[]]; [ exact (flag_01 disk_presentation d) | reflexivity ].
  - intros [d|[]]; [ exact (flag_12 disk_presentation d) | reflexivity ].
  - intros [d|[]]; [ exact (flag_23 disk_presentation d) | reflexivity ].
Defined.

Local Definition split_domain : ((DiskFace+Unit)*Circle)%type <~> (DiskFace*Circle + Unit*Circle)%type.
Proof.
  snapply equiv_adjointify.
  - intros [[d|u] z]; [ exact (inl (d,z)) | exact (inr (u,z)) ].
  - intros [[d z]|[u z]]; [ exact (inl d,z) | exact (inr u,z) ].
  - intros [[]|[]]; reflexivity.
  - intros [[] ?]; reflexivity.
Defined.

Definition numeric_flag_sphere `{Funext} : flag_realization full_presentation <~> Sphere 2.
Proof.
  pose (f := FlagCells.boundary_loop disk_presentation).
  pose (g := @fst DiskFace Circle).
  pose (h := fun t : Unit*Circle => FlagCells.boundary_loop full_presentation (inr (fst t), snd t)).
  pose (k := @fst Unit Circle).
  refine (_ oE equiv_separate_cells f g h k oE _).
  2: { snapply (equiv_pushout split_domain equiv_idmap equiv_idmap).
       all:intros [[d|[]] z]; reflexivity. }
  change (Pushout (pushl' f g o h) k <~> Susp (Sphere 1)).
  snapply (equiv_pushout (equiv_S1_Circle^-1 oE prod_unit_l Circle)
    (@equiv_contr_unit _ flag_disk_contr) equiv_idmap).
  all: intros [[] z]; reflexivity.
Defined.
