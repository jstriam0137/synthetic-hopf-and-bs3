{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenTenFibre where

-- At the first dimension beyond the ordinary EHP range the
-- comparison has kernel killed by three. This suffices at two.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; _+_; _^_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StemSeven.TorsionTransfer using (two)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)
open import TenLetterComparison using (James; Agreement)
open import TenLetterFibre using (X)
import TenLetterFibre
import BinaryReach
import AdjointWhiteheadImage

module J = AdjointWhiteheadImage.At 8
E₁₀ = suspMapπ'Hom {A = X} 27
P = π'∘∙Hom 27 J.W.w
A = π'Gr 27 X
B = π'Gr 27 (S₊∙ 19)
c = π'-comm 26 {A = X}
private
  module Three (s k : ℕ) where
    module V = Stem s using (step)
    e = compGroupEquiv (V.step k) (compGroupEquiv (V.step (1 + k)) (V.step (2 + k)))
    abstract
      onto : isSurjective (GroupEquiv→GroupHom e)
      onto x = T.∣ invEq (fst e) x , secEq (fst e) x ∣₁

module On (h : James) (a : Agreement h) where
  open TenLetterFibre.On h a using (module G; j; eighteen; kernel; include)
  private
    abstract
      low : isSurjective (G.A→B 18)
      low y = G.Ker-B→fib⊂Im-A→B 17 y (isContr→isProp eighteen _ _)

  private module U = J.On h j (λ _ → refl) low
  module Before = U.Degree 25 (Three.onto 8 8) using (onto-H)
  module Current = U.Degree 26 (Three.onto 9 7)
  module Detect = BinaryReach.OddKernel c include 3 (two 1) kernel using (agree)
  H₁₁ = J.L.H h 27
  open Before public using (onto-H)
  open Current.H public using (annihilate)

  abstract
    lift : Killed 2 B → (r : ℕ) (x : fst A) → Period (2 ^ r) A x → isInKer E₁₀ x → isInIm P x
    lift exp r x p q = T.map (λ { (v , t) → v ,
      Detect.agree 1 r (fst P v) x (send {n = 2} P v (exp v)) p t }) (Current.kernel x q)
