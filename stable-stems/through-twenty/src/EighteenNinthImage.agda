{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenNinthImage where

-- The exceptional coefficient three in word degree 30 occurs
-- too late to obstruct division of the boundary. It remains to
-- test the image of π₂₇(S⁹) inside π₂₉(S¹¹).

open import Cubical.Foundations.Prelude

private module LastWordRange where
  -- For stem 2+t on S^(3+g), the last necessary column has index
  -- 9+t+g. Applying the graph directly saves the following column.

  open import Cubical.Foundations.Pointed

  private module GraphFibreRange where
    -- A regular graph determines the whole mapping type on the fibre.
    -- Unlike the argument by restriction, this needs no test one degree
    -- higher. The base must be sufficiently connected for both evaluations.
    open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; isHomogeneousPath)
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
    open import Cubical.Data.Nat using (ℕ; _+_)
    open import Cubical.HITs.Susp using (Susp∙)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Connected using (isConnected)
    open import Cubical.Algebra.AbGroup.Base using (AbGroup)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
    open import FibreCohomology using (Null; Acyclic)
    import GraphTrace

    abstract
      constants : (X Y : Pointed₀) → isHomogeneous Y → isContr (X →∙ Y) → Null (typ X) (typ Y)
      constants X Y h c = isoToIsEquiv (iso (λ y _ → y) (λ f → f (pt X))
        (λ f → cong fst (isContr→isProp (subst (λ Z → isContr (X →∙ Z)) (h (f (pt X))) c)
          (const∙ X (typ Y , f (pt X))) (f , refl))) (λ _ → refl))

    module At (X : Pointed₀) (c : isConnected 5 (typ (Ω (Susp∙ (typ (Susp∙ (typ X)))))))
      (A : AbGroup ℓ-zero) (q : ℕ) where
      module G = GraphTrace.On.At X c (EM∙ A (4 + q))
      F = G.H.F
      open G.A.W using (compare)
      private
        shift : EM∙ A q ≡ Ω (Ω G.L)
        shift = EM≃ΩEM+1∙ q ∙ cong Ω (EM≃ΩEM+1∙ (1 + q) ∙ cong Ω
          (EM≃ΩEM+1∙ (2 + q) ∙ cong Ω (EM≃ΩEM+1∙ (3 + q))))

      abstract
        acyclic : isEquiv compare → Acyclic (typ F) A q
        acyclic e = subst (λ Z → Null (typ F) (typ Z)) (sym shift)
          (constants F (Ω (Ω G.L)) (isHomogeneousPath _ _)
            (isOfHLevelRespectEquiv 0
              (G.Bounded.equiv (3 + q) (hLevelEM A (4 + q)) (isContr→isOfHLevel 3 test)) test))
          where
          test : isContr G.C
          test = equiv-proof e _

  open import Cubical.Data.Nat using (ℕ; suc; _+_; isEvenT)
  open import Cubical.HITs.Sn using (sphereConnected)
  open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr')
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import LoopDetection using (Mod)
  open import PrimaryVanishing using (Free)
  open import RelativeMultiple using (Divisible)
  open import MultipleLift using (Divides)
  open import OddWordRange using (Factors)
  import OddWordRange
  import WordDivision

  import DoubleUnit
  import DoubleImageDivision

  module At (t g p : ℕ) (even : isEvenT (4 + g)) where
    module A = OddWordRange.At t g p even
    open A using (j; r; module S)
    module B = WordDivision.At g (suc r) p
    module M = B.U.With.V (S.connected refl)
    module D = DoubleImageDivision.At S.X (3 + r) p
    E² = B.A.V.E
    private
      c = isConnectedSubtr' g 5 (isConnectedPath (5 + g) (sphereConnected (5 + g)) (pt S.W) (pt S.W))

    abstract
      fibre : Factors p j → Mod p B.U.Q.fib (5 + r)
      fibre w H h = GraphFibreRange.At.acyclic S.X c H (5 + r)
        (A.A.W.At.R.H.promote H (9 + r) (A.test w H h))

      boundary : Factors p j → D.Boundary
      boundary w = M.L.At.divide (2 + r) (M.vanishing (2 + r) (fibre w))

      divides : Factors p j → Divides p E²
      divides w = DoubleUnit.On.At.transfer S.X (4 + r) p
        (B.A.V.C.With.from-fibre (S.connected refl) (fibre w))

      above : Factors p j → Free p (π'Gr (4 + r) S.X) → Free p (π'Gr (6 + r) S.W)
      above w = PrimaryVanishing.At.along p E² (divides w)

      next : Factors p j → D.Previous → Divisible p (π'Gr (5 + r) S.X) →
        Divisible p (π'Gr (7 + r) S.W)
      next w = B.from-fibre (boundary w)

open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import PrimaryVanishing using (Free)
open import RelativeMultiple using (Divisible)
open import StemSeven.TorsionTransfer using (inverse)

import OddWordRange
import SeventeenUnstableOdd
import EighteenUnstableGenerated
import EighteenAway
import FiniteCancellation

module A = LastWordRange.At 15 6 3 tt
module D = A.D
module I = D.Via (π'-comm 27 {A = S₊∙ 11}) (idGroupHom {G = D.H})
E² = D.L.E
Test = (x : fst D.G) → I.M.D.Has (fst E² x)

abstract
  boundary : D.Boundary
  boundary = A.boundary (OddWordRange.one (inverse 3 2 2 1 refl))

  divide : Test → Divisible 3 D.H
  divide = I.divide SeventeenUnstableOdd.Three.nine boundary

  eleven : Test → Free 3 (π'Gr 28 (S₊∙ 11))
  eleven t = FiniteCancellation.At.cancel (EighteenUnstableGenerated.Eleven.A.G 18)
    3 EighteenUnstableGenerated.eleven (divide t)

module From (t : Test) = EighteenAway.High 3 (inverse 3 2 2 1 refl) (eleven t)
