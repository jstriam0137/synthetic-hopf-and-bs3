{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySixthLower where

-- E₅ loses at most one bit from π₂₅ S⁵. The James invariant
-- contributes 32 independent values by injectivity one degree below.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module HopfBoundaryExact where
  -- The predecessor of suspension in the James sequence.
  open import Cubical.Foundations.Equiv using (isEquiv; secEq; _≃_)
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (ℕ; suc)
  import Cubical.HITs.Susp
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  import LoopHopf
  open IsGroupHom

  module At (X Y : Pointed₀) where
    module L = LoopHopf.Between X Y
      using (module Degree; module Source; module Target; module With; H; James; σ)

    module On (h : L.James) (j : X →∙ π'LES.fib h)
      (triangle : (x : typ X) → fst (fst j x) ≡ fst L.σ x)
      (n : ℕ) (e : isEquiv (fst (π'∘∙Hom n j))) where
      module A = L.With h j triangle n
      open L.Degree h j triangle n e public
      open A public using (E; annihilate)
      private
        module F = π'LES h
        module D = L.Target (suc n)
        i : fst (π'Gr n X) ≃ fst (π'Gr n F.fib)
        i = fst A.include , e

      abstract
        vanishing : (x : fst (π'Gr (suc (suc n)) (Cubical.HITs.Susp.Susp∙ (typ Y)))) →
          isInKer E (fst boundary x)
        vanishing x = A.square _ ∙ cong (fst (L.Source.up n))
          (cong (fst A.project) (secEq i (fst (F.B→fib n) (fst D.down x))) ∙
            F.Im-B→fib⊂Ker-fib→A n _ T.∣ fst D.down x , refl ∣₁)
          ∙ pres1 (snd (L.Source.up n))

        onto : isInjective E → isSurjective (L.H h (suc n))
        onto mono y = hit y (mono (fst boundary y) (vanishing y))

open import Cubical.Foundations.Equiv using (invEq; retEq; invEquiv)
open import Cubical.Data.Fin using (Fin; factorEquiv)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import StemThree.FiniteFamilyBound using (source-bound; isPropBound)
open import StemThree.BoundTransfers using (fin-bound; group-equiv-bound)
open import ChosenCharts using (C; _⊕_)
open import BinaryAscent using (Lower; through)
open import BinaryBounds using (Upper)
open import FiniteKernelLift using (Family)
open import OddSphereFiniteness using (module Odd)
open import ThreeByThree using (send; Period)
open import PeriodCharts using (period)
open import KernelLabels using (Reach)
open import TwentySixthExact
import BinaryKernelBound
import BinaryReach
import BinaryDescent
import FiniteKernelComparison

import NineteenSixExact as Old
import SixJames

module Kernel = BinaryKernelBound.At c₅ E₅ using (BoundAt; bound)
private module V = HopfBoundaryExact.At (S₊∙ 5) (S₊∙ 10) using (module On)
A₁₁ = π'Gr 26 (S₊∙ 11)
Model = (C 16 ⊕ C 2) ⊕ C 3 ⊕ C 5

module From (e : GroupEquiv Model Y) (d : GroupEquiv (C 2) A₁₁) (mono : isInjective Old.E₅) where
  private
    u = invEquiv (factorEquiv {16} {2})
    point : Fin 32 → fst Model
    point i = fst u i , GroupStr.1g (snd (C 3 ⊕ C 5))

  family : Family 32 (fst Y)
  family = (λ i → fst (fst e) (point i)) , λ {i} {j} t →
    sym (retEq u i) ∙ cong (λ z → invEq u (fst z))
      (sym (retEq (fst e) (point i)) ∙ cong (invEq (fst e)) t ∙ retEq (fst e) (point j)) ∙ retEq u j

  abstract
    order : (i : Fin 32) → Period 16 Y (fst family i)
    order i = send {n = 16} (GroupEquiv→GroupHom e) (point i)
      (≡-× (≡-× (period 15 1 _) (period 1 8 _)) refl)

  module Given (h : SixJames.James) (p : SixJames.Agreement h) where
    module J = On.J h p using (module D; comparison; through₂₄; through₂₅)
    module Previous = V.On h J.D.j (λ _ → refl) 23 (J.comparison 22 J.through₂₄) using (onto)
    module Above = V.On h J.D.j (λ _ → refl) 24 (J.comparison 23 J.through₂₅)
      using (annihilate; boundary; previous; vanishing)
    module D = FiniteKernelComparison.Along Above.boundary E₅ Above.vanishing Above.previous 2
      (fst d) (isFinSet→Discrete (Odd.finite 1 19))
    module Count = BinaryDescent.Step c₅ c₆ E₅ using (detect; extend)

    abstract
      bound : Kernel.BoundAt 2
      bound = Kernel.bound 2 (fst Above.boundary) (λ _ x _ → Above.previous x)
        (source-bound (fst Above.boundary) (group-equiv-bound d (fin-bound 2)))

      reach : (i : Fin 32) → Reach (H h) (fst family i)
      reach i = BinaryReach.lift c₆ (H h) 4 _ (order i) (Previous.onto mono _) finite

      ascent : Lower {A₅} 8 c₅ → Lower {A₆} 128 c₆
      ascent a = through c₅ c₆ E₅ (H h) Above.annihilate 2 4 32 bound
        (λ _ x y → D.compare (fst x) (fst y)) a family reach

      descent : Upper {A₆} 128 c₆ → Upper {A₅} 8 c₅
      descent b = Count.extend 4 2 (fst Above.boundary)
        (Count.detect (H h) Above.annihilate (Previous.onto mono) finite 31 4 4 b family order)
        (λ _ x _ → Above.previous x)
        (source-bound (fst Above.boundary) (group-equiv-bound d (fin-bound 2)))

  abstract
    ascent : Lower {A₅} 8 c₅ → Lower {A₆} 128 c₆
    ascent a = T.rec T.squash₁ (λ { (h , p) → Given.ascent h p a }) SixJames.extension

    descent : Upper {A₆} 128 c₆ → Upper {A₅} 8 c₅
    descent b r = T.rec (isPropBound _ _) (λ { (h , p) → Given.descent h p b r }) SixJames.extension
