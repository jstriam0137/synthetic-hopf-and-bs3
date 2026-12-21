{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaOrbit where

-- The entire bracket is a single coset of the doubles. The last
-- nullhomotopy need not be unique. Instead, it can be changed by
-- travelling around a loop of the last map, since η hits η².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.Equiv using (invEq; secEq; equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fifth-stem)
open import HigherStems.ScalarComposition using (degree)
open import SuspensionComposition using (raise)
open import LowProducts using (η)
open import EpsilonNu using (ν₂₆)
open import EpsilonBracket using (Representative; module On)
open import KappaConstruction using (Member; at; Kappa; stable-closed)
open import KappaProductsExact using (eta-onto; epsilon-zero)
import TwelfthStable
import KappaOuter
import FourfoldComparison

private
  module X = GroupStr (snd KappaOuter.G)
  module Y = GroupStr (snd (Stem.G 14 0))
  module For (w : Representative) where
    module J = FourfoldComparison.For {U = S₊∙ 29} (raise 17 9 8 (fst w)) ν₂₆ (η 26) (degree 29 2)
    module V = J.Exact (TwelfthStable.stable 4) (fifth-stem 19)
      (λ v → eta-onto S.∣ v ∣₂) (epsilon-zero w)
    module O = KappaOuter.For (raise 17 9 8 (fst w)) ν₂₆ (η 26)
    module F = On.Four w

    abstract
      total : (c : F.System) (y : fst KappaOuter.G) → Member y →
        T.∥ Σ[ u ∈ fst KappaOuter.G ] KappaOuter.Twice u X.· F.value c ≡ y ∥₁
      total c@(p , q , r , s , t) y m =
        transport (O.At.orbit p q r t s y) (V.complete c y (at w y m))

  abstract
    difference : (x y : fst KappaOuter.G) → Member x → Member y →
      T.∥ Σ[ u ∈ fst KappaOuter.G ] KappaOuter.Twice u X.· x ≡ y ∥₁
    difference x y m n = T.rec T.squash₁ (λ { (w , l) → T.rec T.squash₁
      (λ { (c , e) → T.map (λ { (u , t) → u , cong (KappaOuter.Twice u X.·_) (sym e) ∙ t })
        (For.total w c y n) }) l }) m

G = Stem.G 14 0
Same : fst G → fst G → Type₀
Same x y = T.∥ Σ[ u ∈ fst G ] (pos 2 ℤ[ G ]· u) Y.· x ≡ y ∥₁

private
  up = Stem.stabilize 14 2
  e = fst up
  h = GroupEquiv→GroupHom up
  abstract
    descend : (x y : fst G) → Kappa x → Kappa y → Same x y
    descend x y m n = T.map (λ { (u , t) → invEq e u ,
      isoFunInjective (equivToIso e) _ _ (IsGroupHom.pres· (snd h) _ _
        ∙ cong (X._· fst e x) (homPresℤ· h (invEq e u) (pos 2) ∙ cong KappaOuter.Twice (secEq e u))
        ∙ t) }) (difference (fst e x) (fst e y) m n)

abstract
  orbit : (x : fst G) → Kappa x → (y : fst G) → Kappa y ≡ Same x y
  orbit x m y = hPropExt T.squash₁ T.squash₁ (descend x y m)
    (T.rec T.squash₁ λ { (u , t) → subst Kappa t (stable-closed m u) })
