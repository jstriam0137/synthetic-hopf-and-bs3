{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SourceHalves where

-- An exponent bound on π₁₁(S³) lets us run the boundary argument
-- before suspension. The only possible remaining contribution comes
-- from π₁₀(S²) and is killed by 15.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.FiniteFamilyBound using (isPropBound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (ten-two)
open import StemEightBound using (A₃; SourceTwo)
open import OddKernel using (A₂; E₂)
import JamesTest
import BoundaryHalves as B

Exponent : Type₀
Exponent = (x : fst A₃) → pos 32 ℤ[ A₃ ]· x ≡ 1π' 11

private
  open IsGroupHom

  -- On a class of period 15, multiplication by 8 inverts
  -- multiplication by 32 since 8 · 32 = 1 + 17 · 15.
  abstract
    bottom : Exponent → (z : fst A₂) → isInKer E₂ z
    bottom kill z = sym (snd (inverse 15 32 8 17 refl) A₃ (fst E₂ z)
      (sym (homPresℤ· E₂ z (pos 15)) ∙ cong (fst E₂) (Chart.period 14 A₂ ten-two z)
        ∙ pres1 (snd E₂)))
      ∙ cong (pos 8 ℤ[ A₃ ]·_) (kill (fst E₂ z)) ∙ rUnitℤ· A₃ (pos 8)

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  private
    module H = B.On h p
    open H using (D; V; d; Halves; module L; module G)
    module J = JamesTest.On h p
    open L.C using (project)
    module M = GroupStr (snd D)
    module N = GroupStr (snd V)
    module K = GroupStr (snd A₃)

    abstract
      -- Lift two more times after the three lifts of the stable proof.
      lifts : Halves → (y : fst D) →
        T.∥ Σ[ w ∈ fst D ] fst d (pos 32 ℤ[ D ]· w) ≡ fst d y ∥₁
      lifts halves y = T.rec T.squash₁ (λ { (a , ea) →
        T.rec T.squash₁ (λ { (b , eb) →
          T.map (λ { (w , ew) → w , homPresℤ· d w (pos 32)
            ∙ multiply V (fst d w) 2 16
            ∙ cong (pos 2 ℤ[ V ]·_) (multiply V (fst d w) 2 8
              ∙ cong (pos 2 ℤ[ V ]·_) (sym (homPresℤ· d w (pos 8)) ∙ ew) ∙ eb) ∙ ea })
            (H.eighth halves b) }) (H.lift-half halves a) }) (H.lift-half halves y)

      kernel : Exponent → (y : fst D) → isInKer d y → isInKer project y
      kernel kill y e = T.rec (S.squash₂ _ _) (λ { (z , r) →
        cong (fst project) (sym r) ∙ L.triangle z ∙ bottom kill z })
        (G.Ker-B→fib⊂Im-A→B 8 y e)

      agree : Exponent → (y w : fst D) → fst d w ≡ fst d y → fst project y ≡ fst project w
      agree kill y w e =
        sym (K.·IdR _) ∙ cong (fst project y K.·_) (sym (K.·InvL (fst project w)))
        ∙ K.·Assoc _ _ _
        ∙ cong (K._· fst project w)
          (cong (fst project y K.·_) (sym (presinv (snd project) w))
          ∙ sym (pres· (snd project) y (M.inv w))
          ∙ kernel kill (y M.· M.inv w) (pres· (snd d) y (M.inv w)
            ∙ cong₂ N._·_ (sym e) (presinv (snd d) w) ∙ N.·InvR _))
        ∙ K.·IdL _

  abstract
    vanish : Exponent → Halves → (y : fst D) → isInKer project y
    vanish kill halves y = T.rec (S.squash₂ _ _) (λ { (w , e) →
      agree kill y (pos 32 ℤ[ D ]· w) e ∙ homPresℤ· project w (pos 32) ∙ kill (fst project w) })
      (lifts halves y)

    injective : Exponent → Halves → isInjective J.H
    injective kill halves x e = T.rec (S.squash₂ _ _) (λ { (y , r) →
      sym r ∙ vanish kill halves y }) (L.Reduction.over x e)

    bound : Exponent → Halves → SourceTwo
    bound kill halves n f = T.map (λ { (label , same) →
      label , λ i j e → isInjective→isMono J.H (injective kill halves) (same i j e) }) (J.two n f)

reduce : Exponent → T.∥ B.Witness ∥₁ → SourceTwo
reduce kill = T.rec (isPropBound 2 (fst A₃)) λ { (h , p , t) → On.bound h p kill t }
