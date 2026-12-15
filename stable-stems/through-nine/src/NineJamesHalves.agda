{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineJamesHalves where

-- For the middle fibre G, the degree-thirteen comparison gives
-- halving in degrees ten and eleven. The corresponding terms for
-- the bottom sphere have orders 15 and 2, respectively.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (pt)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isInjective; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (ten-two)
open import LowClassification using (eleven-two)
open import FibreCohomology using (fibre; down)
open import LoopDetection using (Mod)
import JamesTest
import JamesFibreComparison as J
import JamesRestriction as R
import BottomConnectivity as B
import JamesConnectivity as C
import NineJamesComparison as Comparison
import NineJamesDetection as Detection

private
  S₂ = π'Gr 9 (S₊∙ 2)
  module P = GroupStr (snd S₂)

  no-two : (x : fst S₂) → pos 2 ℤ[ S₂ ]· x ≡ P.1g → x ≡ P.1g
  no-two x p = sym (P.·IdR x) ∙ cong (x P.·_)
    (sym (multiply S₂ x 7 2 ∙ cong (pos 7 ℤ[ S₂ ]·_) p ∙ rUnitℤ· S₂ (pos 7)))
    ∙ Chart.period 14 S₂ ten-two x

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module L = J.On h p
  module F = L.C.F
  module G = L.G
  D = π'Gr 10 F.fib
  V = π'Gr 9 G.fib
  W = π'Gr 10 G.fib
  d = G.B→fib 9
  private module Detect = Detection.For G.fib (C.On.connected-four h p)

  abstract
    acyclic : Mod 2 G.fib 11
    acyclic A two = fibre (fst L.j) (B.Fibre.connected h) A 11
      (isEquiv→isEmbedding (R.restriction (fst h) refl (fst L.j)
        (λ _ → refl) A 12 (Comparison.On.comparison h p A two))) (pt F.fib)

    halves₁₀ : (x : fst V) → T.∥ Σ[ v ∈ fst V ] pos 2 ℤ[ V ]· v ≡ x ∥₁
    halves₁₀ = Detect.halves 7 (λ A two → down A 10 (acyclic A two))

    halves₁₁ : (x : fst W) → T.∥ Σ[ v ∈ fst W ] pos 2 ℤ[ W ]· v ≡ x ∥₁
    halves₁₁ = Detect.halves 8 acyclic

    lift-half : (y : fst D) →
      T.∥ Σ[ w ∈ fst D ] pos 2 ℤ[ V ]· fst d w ≡ fst d y ∥₁
    lift-half y = T.rec T.squash₁ (λ { (v , e) →
      T.map (λ { (w , r) → w , cong (pos 2 ℤ[ V ]·_) r ∙ e })
        (G.Ker-fib→A⊂Im-B→fib 9 v (no-two _
          (sym (homPresℤ· (G.fib→A 9) v (pos 2))
          ∙ cong (fst (G.fib→A 9)) e
          ∙ G.Im-B→fib⊂Ker-fib→A 9 (fst d y) T.∣ y , refl ∣₁))) }) (halves₁₀ (fst d y))

    injective₁₁ : isInjective (G.A→B 10)
    injective₁₁ x e = T.rec (S.squash₂ _ _) (λ { (y , r) →
      T.rec (S.squash₂ _ _) (λ { (z , s) → sym r
        ∙ cong (fst (G.fib→A 10)) (sym s) ∙ homPresℤ· (G.fib→A 10) z (pos 2)
        ∙ Chart.period 1 (π'Gr 10 (S₊∙ 2)) eleven-two _ }) (halves₁₁ y) })
      (G.Ker-A→B⊂Im-fib→A 10 x e)

    mono₁₁ : isMono (G.A→B 10)
    mono₁₁ = isInjective→isMono (G.A→B 10) injective₁₁
