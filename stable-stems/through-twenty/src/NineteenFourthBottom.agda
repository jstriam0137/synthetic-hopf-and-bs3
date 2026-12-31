{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenFourthBottom where

-- The quaternionic splitting gives a family of 128 classes killed
-- by four on S⁴.  Only the two odd factors are omitted.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv; invEq; retEq)
open import Cubical.Data.Nat using (suc; _+_; _·_)
open import Cubical.Data.Fin using (Fin; factorEquiv)
open import Cubical.Data.Sigma using (≃-×; ≡-×; _×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; idGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemSeven.TorsionTransfer using (module Torsion)
open import ChosenCharts using (C; _⊕_)
open import PlaneExtension using (Line)
open import SixteenEightChart using (Q; K)
open import NineteenUnstableAssembly using (Odd)
open import NineteenThirdLow using (twenty-three-four)
open import UnstableClient using (quaternionic)
open import OddSphereFiniteness using () renaming (module Odd to Spheres)
open import BoundedSuspension using (Bounded)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)
open import PeriodCharts using (period; both)
open import FiniteKernelLift using (Family; chart)
open import BinaryAscent using (Lower)
import BinaryProductBound
import CyclicPrimaryLine

A₄ = π'Gr 22 (S₊∙ 4)
A₅ = π'Gr 23 (S₊∙ 5)
E₄ = suspMapπ'Hom {A = S₊∙ 4} 22
c₄ = π'-comm 21 {A = S₊∙ 4}
c₅ = π'-comm 22 {A = S₊∙ 5}

private
  module P = BinaryProductBound.At c₄ (π'-comm 20 {A = S₊∙ 3}) (quaternionic 21) using (finite)
  module M = Torsion A₄ c₄ 4 using (group)
  module V = Torsion A₄ c₄ 2 using (group)
  module L = CyclicPrimaryLine.With {G = C 4} 0 1 3 idGroupEquiv refl using (family; line; member)
  module O = GroupStr (snd Odd)
  e = fst twenty-three-four
  h = GroupEquiv→GroupHom twenty-three-four

  cube : Fin 16 ≃ fst Q
  cube = compEquiv (invEquiv (factorEquiv {2} {8}))
    (≃-× (idEquiv _) (compEquiv (invEquiv (factorEquiv {2} {4}))
      (≃-× (idEquiv _) (invEquiv (factorEquiv {2} {2})))))

  all : Family 128 (fst Q × fst Line)
  all = chart 16 8 (≃-× cube (invEquiv (factorEquiv {2} {4})))

  bits : Family 64 (fst Q × fst K)
  bits = chart 16 4 (≃-× cube (invEquiv (factorEquiv {2} {2})))

  abstract
    two : Killed 2 Q
    two = both {C 2} {C 2 ⊕ K} 2 (period 1 1)
      (both {C 2} {K} 2 (period 1 1) (both {C 2} {C 2} 2 (period 1 1) (period 1 1)))

    q : Killed 4 Q
    q = both {C 2} {C 2 ⊕ K} 4 (period 1 2)
      (both {C 2} {K} 4 (period 1 2) (both {C 2} {C 2} 4 (period 1 2) (period 1 2)))

    l : Killed 4 Line
    l = both {C 2} {C 4} 4 (period 1 2) (period 3 1)

    order : (x : fst Q) (y : fst Line) → Period 4 A₄ (fst e (x , y , O.1g))
    order x y = send {n = 4} h _ (≡-× (q x) (≡-× (l y) refl))

  include : fst Q × fst Line → fst (M.group)
  include (x , y) = fst e (x , y , O.1g) , order x y

  abstract
    mono : {x y : fst Q × fst Line} → include x ≡ include y → x ≡ y
    mono {x} {y} t = cong (λ z → fst z , fst (snd z))
      (sym (retEq e (fst x , snd x , O.1g)) ∙ cong (invEq e) (cong fst t)
        ∙ retEq e (fst y , snd y , O.1g))

  double : fst Q × fst K → fst (Q ⊕ Line ⊕ Odd)
  double (x , a , b) = x , (a , fst L.line b) , O.1g

  point : fst Q × fst K → fst V.group
  point (x , a , b) = fst e (double (x , a , b)) , send {n = 2} h (double (x , a , b))
    (≡-× (two x) (≡-× (≡-× (period 1 1 a) (L.member b)) refl))

  abstract
    unique : (x y : fst Q × fst K) → point x ≡ point y → x ≡ y
    unique x y t = let z = sym (retEq e (double x)) ∙ cong (invEq e) (cong fst t)
                            ∙ retEq e (double y) in
      ≡-× (cong fst z) (≡-× (cong (λ w → fst (fst (snd w))) z)
        (snd L.family {snd (snd x)} {snd (snd y)} (cong (λ w → snd (fst (snd w))) z)))

abstract
  involutions : Family 64 (fst V.group)
  involutions = (λ i → point (fst bits i)) , λ {i} {j} t →
    snd bits {i} {j} (unique (fst bits i) (fst bits j) t)

  finite : Bounded A₄
  finite = T.map2 (λ { (m , a) (n , b) → n + m · suc n , P.finite m n a b })
    (Spheres.bounded 2 15) (Spheres.bounded 0 18)

  four : Lower {A₄} 128 c₄
  four = T.∣ 2 , (λ i → include (fst all i)) , (λ {i} {j} t →
    snd all {i} {j} (mono {fst all i} {fst all j} t)) ∣₁
