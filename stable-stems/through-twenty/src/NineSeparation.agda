{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineSeparation where

-- Separate the Whitehead square followed by ν² from zero and from 8σ₉².

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import LowProducts using (ν)
open import ThreeByThree using (send)
open import FourteenthFiveDescent using (H; A)
open import FourteenthDescent using (A₉; module Nine)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import FourteenthSixDescent using (A₆; E₆)
open import FourteenOctonionKernel using (σ²₉)
open import NineWhiteheadCube
open import SevenBinaryChart using (first)
import NineBinaryChart
import NineBinaryInput as N
import SevenBinaryBound as B
import FourteenSixBinaryBound as F
import FourteenFifthKernelMark as K
import SixJames
import SixFourthFibre
import SixHopfParity as S
open IsGroupHom

private
  module At (h : SixJames.James) (p : SixJames.Agreement h) where
    module J = S.L.With h (SixFourthFibre.On.D.j h p) (λ _ → refl) 18
    abstract
      misses : (v : fst K.Bit.group) → ¬ (fst E³ (fst K.up v) ≡ wν²)
      misses v t = T.rec Empty.isProp⊥ (λ { (x , r , s , live) →
        let u = fst K.up v
            c = fst E₆ u , send {n = 8} E₆ u (multiply A₆ u 4 2 ∙ cong (pos 4 ℤ[ A₆ ]·_)
              (send {n = 2} FourteenthFiveDescent.E₅ (fst v) (snd v)) ∙ rUnitℤ· A₆ (pos 4))
            d = fst E₆ x , send {n = 8} E₆ x (multiply A₆ x 4 2 ∙ cong (pos 4 ℤ[ A₆ ]·_) r ∙ rUnitℤ· A₆ (pos 4))
            a = u , multiply A₆ u 2 2 ∙ cong (pos 2 ℤ[ A₆ ]·_) (send {n = 2} FourteenthFiveDescent.E₅ (fst v) (snd v)) ∙ rUnitℤ· A₆ (pos 2)
            b = x , multiply A₆ x 2 2 ∙ cong (pos 2 ℤ[ A₆ ]·_) r ∙ rUnitℤ· A₆ (pos 2)
            eq = isInjective→isMono F.next F.injective {a} {b}
              (cong fst (isInjective→isMono N.up N.injective {c} {d} (t ∙ sym s)))
        in live (cong (fst (H h)) (sym (cong fst eq)) ∙ J.annihilate (fst v)) }) (test h p)

abstract
  separate : ¬ (pos 8 ℤ[ A₉ ]· σ²₉ ≡ wν²)
  separate q = T.rec Empty.isProp⊥ (λ { (h , p) → T.rec Empty.isProp⊥ (λ { (v , t) →
    At.misses h p v (cong (fst FourteenOctonionKernel.E²) (t ∙ sym (homPresℤ· N.include first (pos 4)))
      ∙ sym NineBinaryChart.compare ∙ q) }) (B.fourth first) }) SixJames.extension

  live : ¬ (wν² ≡ 1π' 23)
  live q = T.rec Empty.isProp⊥ (λ { (h , p) → At.misses h p (Cubical.Algebra.Group.Base.GroupStr.1g (snd K.Bit.group))
    (cong (fst E³) (pres1 (snd K.up)) ∙ pres1 (snd E³) ∙ sym q) }) SixJames.extension
