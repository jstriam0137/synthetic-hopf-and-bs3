{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenSixTodaHalf where

-- Every postcomposition ambiguity belongs to twice the Whitehead
-- line. Hence we can arrange the exact identity 2x = W₆σ².
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import StemSeven.TorsionTransfer using (module Torsion)
open import NineteenSquareLine using (first)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Homotopy.Group.Base using (1π')
open import LowProducts using (ν; η)
open import SixMooreValue using (module Triple)
open import NineteenSixMidpoint using (two; module Given)
open import NineteenSixToda using (v; h; suspended; exists; module Bracket)
import NineteenSixKernel as K
import TodaRightReading
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import SixthTrace using (module W)
open import NineteenSixOrder using (Long)
open import NineteenMuVariation public using (axis)
open S using (∣_∣₂)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ThreeByThree using (send; Period)
open import StemThree.TwoPrimaryReadout using (multiply)
open import NineteenSixExact using (A₆; c₆; sixteen)
open import NineteenSixBound using (attach)
open import NineteenSixSaturation using (d)

open IsGroupHom

w = fst attach first
Normalized : fst A₆ → Type₀
Normalized x = Bracket.Member x × (pos 2 ℤ[ A₆ ]· x ≡ w)

private
  module A = TodaRightReading.At (ν 1) (η 6) v 2
  module C = A.A.A
  abstract
    mark : fst C.pre W.square ≡ w
    mark = cong (fst attach) suspended
    divides : (z : fst C.R) → T.∥ Σ[ s ∈ fst C.L ]
      pos 2 ℤ[ A₆ ]· fst C.pre s ≡ fst C.post z ∥₁
    divides z = T.map (Sum.rec (λ p → 1π' 11 , cong (pos 2 ℤ[ A₆ ]·_) (pres1 (snd C.pre))
      ∙ rUnitℤ· A₆ (pos 2) ∙ sym p)
      (λ p → pos 4 ℤ[ C.L ]· W.square , cong (pos 2 ℤ[ A₆ ]·_)
        (homPresℤ· C.pre W.square (pos 4) ∙ cong (pos 4 ℤ[ A₆ ]·_) mark)
        ∙ sym (multiply A₆ w 2 4) ∙ sym p)) (K.all z)
  module Select = A.Normalize c₆ divides

abstract
  half : T.∥ Σ[ x ∈ fst A₆ ] Normalized x ∥₁
  half = T.map (λ { (x , m , p) → x , m , p ∙ mark }) (Select.exists exists W.square Triple.square)
