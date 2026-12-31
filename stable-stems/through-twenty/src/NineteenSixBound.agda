{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenSixBound where

-- The extra James column is zero, so comparison is faithful at 2.
-- It remains to count the image of the Whitehead map on π₂₅(S¹¹).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import LoopDetection using (Mod)
open import FibreCohomology using (fibre)
import SevenRestriction as R
import SixBinaryColumns
import SixBinaryHalves
import SuspensionColumns as Columns
import OddJames as O
open import StemThree.FiniteFamilyBound using (ImageBound; image-postcompose; isPropBound)
open import NineteenSixExact using (A₆; c₆; finite)
open import FourteenthDescent using (ten)
open import FourteenUpperComplete using (passage)
open import SixthBoundaryTrace using (module W)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
import SixthBoundaryTrace
import BinaryKernelBound
import BinaryJamesRange

E₆ = suspMapπ'Hom {A = S₊∙ 6} 24
attach = π'∘∙Hom 24 W.w
module Kernel = BinaryKernelBound.At c₆ E₆
module Cup = SixBinaryHalves.Cup

module On (h : Cup.James) (p : Cup.Agreement R.encode R.u h) where
  module J = SixBinaryHalves.On h p
  module G = J.G
  module F = J.I₀.F

  abstract
    high : Mod 2 G.fib 25
    high U two = fibre (fst J.D.j) (isConnectedSubtr 3 4 J.D.first) U 25
      (isEquiv→isEmbedding (R.restriction (fst h) refl (fst J.D.j) (λ _ → refl) U 26
        (C.embedding 27 (((SixBinaryColumns.On.columns h J.I₀.pulls U two ,
         C.vanishing 25 (N.away 2 0 10 refl)
           (subst (λ W → isContr S.∥ (R.V → W) ∥₂) (sym (O.On.sphere U 6 19)) (N.away 1 6 4 refl))
           (D.away 4 0 4 refl)) ,
         C.vanishing 26 (N.away 2 1 9 refl)
           (subst (λ W → isContr S.∥ (R.V → W) ∥₂) (sym (O.On.sphere U 6 20)) (N.away 1 7 3 refl))
           (D.away 4 1 3 refl)) ,
         C.vanishing 27 (N.away 2 2 8 refl)
           (subst (λ W → isContr S.∥ (R.V → W) ∥₂) (sym (O.On.sphere U 6 21)) (N.away 1 8 2 refl))
           (D.away 4 2 2 refl))))) (pt F.fib)
      where
      module C = Columns.For.On (S₊∙ 6) R.V
        (isConnectedSubtr 3 10 (isConnectedPath 13 (sphereConnected 13) _ _)) (fst h) U
      module N = R.On U
      module D = R.Domain.On U

  module J₆ = BinaryJamesRange.At (S₊∙ 6) (S₊∙ 12) h J.D.j (λ _ → refl) 22
    (isConnectedSubtr 4 13 J.I₀.connected) high
  module Trace = SixthBoundaryTrace.At 23 ten
    (λ x → T.∣ invEq (fst passage) x , secEq (fst passage) x ∣₁) h p

  abstract
    bound : ImageBound 16 (fst attach) → Kernel.BoundAt 16
    bound small = Kernel.compare J₆.i (J₆.Count.monic finite) 16
      (λ y → fst J₆.i (fst attach y)) (λ _ x _ z → Trace.trace x z)
      (image-postcompose (fst attach) (fst J₆.i) small)

abstract
  upper : ImageBound 16 (fst attach) → Kernel.BoundAt 16
  upper small r = T.rec (isPropBound _ _) (λ { (h , p) → On.bound h p small r })
    (Cup.extension R.encode R.one R.u R.letter)
