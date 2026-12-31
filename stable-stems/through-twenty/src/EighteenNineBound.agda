{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenNineBound where

-- The old E₉ kernel has only two elements. Consequently H₁₀
-- reaches at least four of the eight elements in the ninth stem.
-- The new E₉ kernel is in the image of the odd Whitehead square.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module JamesBoundaryZero where
  -- The suspension kills the boundary in the transported James sequence.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (isEquiv; secEq)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.HITs.Susp using (Susp∙)
  open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import LoopHopf using (module Between)
  open IsGroupHom

  module At (X Y : Pointed₀) (h : Between.James X Y) (j : X →∙ π'LES.fib h)
    (triangle : (x : typ X) → fst (fst j x) ≡ fst (Between.σ X Y) x)
    (n : ℕ) (e : isEquiv (fst (π'∘∙Hom n j))) where
    module A = Between X Y
    module U = A.With h j triangle n using (module F; E; include; project; square)
    module D = A.Degree h j triangle n e

    abstract
      killed : (v : π' (suc (suc (suc n))) (Susp∙ (typ Y))) → isInKer U.E (fst D.boundary v)
      killed v = U.square (fst D.boundary v) ∙ cong (fst (A.Source.up n))
        (cong (fst U.project) (secEq (fst U.include , e) _)
          ∙ U.F.Im-B→fib⊂Ker-fib→A n _ T.∣ fst (A.Target.down (suc n)) v , refl ∣₁)
        ∙ pres1 (snd (A.Source.up n))

open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Data.Sigma using (≃-×)
open import Cubical.Data.Sum.Base as Sum using ()
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; source-bound; image-via; isPropImageBound)
open import StemThree.BoundTransfers using (fin-bound)
open import BinaryFlagChart using (Bit; Plane; Triple)
open import RelativeMultiple using (Killed)
open import ThreeByThree using (send; Period)
open import FiniteKernelLift using (Family)
open import PeriodCharts using (along; both; period)
open import OddSphereFiniteness using (module Odd)
open import BoundedSuspension using (Bounded)
open import BinaryBounds using (Upper; Image; module Along)
open import NineLetterFibre using (James; Agreement; extension; module L)
open import StablePrecomposition using (module StableRight)
open import SeventeenNineLine using (cases; z)
open import NineSuspensionKernel using (module W; module Degree)
import CrowdedBoundary
import KernelLabels
import BinaryReach
import CyclicKernelMultiple
import BinaryCyclicSubquotient

import NineClassification
import TenthComplete as Ten
open Degree 25 6 refl public using (X; E₉; P; Y; kernel; module On)
open IsGroupHom

B = π'Gr 27 (S₊∙ 10)
D = π'Gr 27 (S₊∙ 19)
c = π'-comm 25 {A = S₊∙ 9}
d = π'-comm 26 {A = S₊∙ 10}
module R = Along c d E₉

module Low where
  module A = GroupStr (snd W.G)
  all : Fin 8 ≃ fst Triple
  all = compEquiv (invEquiv (factorEquiv {2} {4}))
    (≃-× (idEquiv _) (invEquiv (factorEquiv {2} {2})))

  abstract
    two : (x : fst Y) → Period 2 X (fst P x)
    two = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      send {n = 2} (StableRight.precompose 10 5 g (S₊∙ 9)) W.square
        (cong (W.square A.·_) (A.·IdR W.square) ∙ W.twice)

    small : ImageBound 2 (fst P)
    small = BinaryCyclicSubquotient.At.Line.bound 5 (Ten.stable 5) P P two (λ x → T.∣ x , refl ∣₁)

    cube : Killed 2 Triple
    cube = both {Bit} {Plane} 2 (period 1 1) (both {Bit} {Bit} 2 (period 1 1) (period 1 1))

open Low public using (two; cube)
open Low using (all; small)

module With (h : James) (a : Agreement h) where
  module J = On h a
  module Old = JamesBoundaryZero.At (S₊∙ 9) (S₊∙ 18) h J.F.j
    (λ _ → refl) 25 (J.F.RangeOf.comparison 24 7 refl)
  δ = Old.D.boundary
  H = L.H h 26

  private
    code : Fin 2 → fst (π'Gr 25 (S₊∙ 9))
    code = ℤ/2-elim {A = λ _ → fst (π'Gr 25 (S₊∙ 9))} (1π' 26) z

    abstract
      old : ImageBound 2 (fst δ)
      old = image-via (fst δ) code (λ x → T.map
        (Sum.rec (λ t → fzero , sym t) (λ t → fone , sym t))
        (cases (fst δ x) (Old.killed x))) (source-bound code (fin-bound 2))

  module Given (e : GroupEquiv Triple D) where
    module Count = CrowdedBoundary.FromImage δ {m = 2} (compEquiv all (fst e))
      (isFinSet→Discrete (Odd.finite 3 16)) old
    xs = Count.witnesses 3 (1 , refl)

    family : Family 4 (fst D)
    family = (λ i → fst (fst xs i)) , λ {i} {j} p → snd xs {i} {j} (kerGroup≡ δ p)

    abstract
      finite : Bounded B
      finite = T.map (λ { (n , t) → 1 + n Cubical.Data.Nat.· 2 ,
        CyclicKernelMultiple.extension E₉ H J.Exact.exact (suc n) 2 t (along 2 e cube) })
        (Odd.bounded 3 17)

      lifts : (i : Fin 4) → KernelLabels.Reach H (fst family i)
      lifts i = BinaryReach.lift d H 1 _ (along 2 e cube _)
        (Old.D.hit _ (snd (fst xs i))) finite

      image : Upper {B} 32 d → Image 8 c E₉
      image bound = R.factor H J.Top.annihilate 3 8 bound family lifts

abstract
  column : ImageBound 2 (fst P)
  column = small

  image : Upper {B} 32 d → Image 8 c E₉
  image bound r = T.rec2 (isPropImageBound 8 (fst (KernelLabels.restricted c E₉ r))) (λ { (h , p) e →
    With.Given.image h p e bound r }) extension (NineClassification.classified 8)

  upper : Upper {B} 32 d → Upper {X} 16 c
  upper bound = R.extend 8 2 (fst P) (image bound) (λ _ x _ → kernel x) small
