{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentySeventhColumn where

-- The same fourth column controls the next two degrees. Between
-- multiples of six all three terms in the restriction calculation vanish.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
open import LoopDetection using (Mod)
open import FibreCohomology using (fibre)
import SevenRestriction as R
import SixBinaryColumns
import SixBinaryHalves
import SuspensionColumns as Columns
import OddJames as O
import BinaryJamesRange
import TwentySeventhTransfer

module Cup = SixBinaryHalves.Cup

module At (h : Cup.James) (p : Cup.Agreement R.encode R.u h) where
  module J = SixBinaryHalves.On h p

  module F = J.I₀.F

  abstract
    high : Mod 2 J.G.fib 26
    high U two = fibre (fst J.D.j) (isConnectedSubtr 3 4 J.D.first) U 26
      (isEquiv→isEmbedding (R.restriction (fst h) refl (fst J.D.j) (λ _ → refl) U 27
        (C.embedding 28 ((((SixBinaryColumns.On.columns h J.I₀.pulls U two ,
         C.vanishing 25 (N.away 2 0 10 refl)
           (subst (λ W → isContr S.∥ (R.V → W) ∥₂) (sym (O.On.sphere U 6 19)) (N.away 1 6 4 refl))
           (D.away 4 0 4 refl)) ,
         C.vanishing 26 (N.away 2 1 9 refl)
           (subst (λ W → isContr S.∥ (R.V → W) ∥₂) (sym (O.On.sphere U 6 20)) (N.away 1 7 3 refl))
           (D.away 4 1 3 refl)) ,
         C.vanishing 27 (N.away 2 2 8 refl)
           (subst (λ W → isContr S.∥ (R.V → W) ∥₂) (sym (O.On.sphere U 6 21)) (N.away 1 8 2 refl))
           (D.away 4 2 2 refl)) ,
         C.vanishing 28 (N.away 2 3 7 refl)
           (subst (λ W → isContr S.∥ (R.V → W) ∥₂) (sym (O.On.sphere U 6 22)) (N.away 1 9 1 refl))
           (D.away 4 3 1 refl))))) (pt F.fib)
      where
      module C = Columns.For.On (S₊∙ 6) R.V
        (isConnectedSubtr 3 10 (isConnectedPath 13 (sphereConnected 13) _ _)) (fst h) U
      module N = R.On U
      module D = R.Domain.On U

  module Transfer = TwentySeventhTransfer.At h J.D.j (λ _ → refl)
    (isConnectedSubtr 4 13 J.I₀.connected) (BinaryJamesRange.below J.G.fib 25 1 high) high
