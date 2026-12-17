{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesColumnFourteen where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (pt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as PT
import NineJamesBouquet as Bouquet
import JamesRestriction as J
open import JamesMixedFourteen using (module Comparison)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import FibreCohomology using (fibre; down)
open import LoopDetection using (Mod)
import JamesTest
import JamesFibreComparison as JamesFibre
import BottomConnectivity as Bottom
import JamesConnectivity as C
import NineJamesDetection as Detection

BottomTwelve = π'Gr 11 (S₊∙ 2)
module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module X = JamesFibre.On h p
  module F = X.C.F
  module G = X.G
  W = π'Gr 11 G.fib
  private module Detect = Detection.For G.fib (C.On.connected-four h p)

  abstract
    acyclic : Mod 2 G.fib 13
    acyclic A two = fibre (fst X.j) (Bottom.Fibre.connected h) A 13
      (isEquiv→isEmbedding (J.restriction (fst h) refl (fst X.j) (λ _ → refl) A 14
        (Bouquet.On.embedding (fst h) A 15 (Comparison.below h p A two)))) (pt F.fib)

    halves₁₂ : (x : fst W) → PT.∥ Σ[ v ∈ fst W ] pos 2 ℤ[ W ]· v ≡ x ∥₁
    halves₁₂ = Detect.halves 9 (λ A two → down A 12 (acyclic A two))

    injective₁₂ : ((x : fst BottomTwelve) → pos 2 ℤ[ BottomTwelve ]· x ≡ GroupStr.1g (snd BottomTwelve)) → isInjective (G.A→B 11)
    injective₁₂ binary x e = PT.rec (S.squash₂ _ _) (λ { (y , r) →
      PT.rec (S.squash₂ _ _) (λ { (z , s) → sym r
        ∙ cong (fst (G.fib→A 11)) (sym s) ∙ homPresℤ· (G.fib→A 11) z (pos 2)
        ∙ binary _ }) (halves₁₂ y) })
      (G.Ker-A→B⊂Im-fib→A 11 x e)
