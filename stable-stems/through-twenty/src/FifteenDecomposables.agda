{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenDecomposables where

-- The decomposable subgroup of the fifteenth stem is precisely the
-- image of multiplication by η. In particular it has exponent ≤ 2.

open import Cubical.Foundations.Prelude

private module FifteenSpectrumZero where
  -- Vanishing of all products in total degree 15 except possibly
  -- those with degrees (1,14) and (7,8), in either order.
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import SpectrumCharts using (G; class; from-base; second; fourth; fifth; sixth; sixth-at-one)
  open SpectrumCharts.Products using (image; zero-class)
  open import SpectrumPairings using (module Pair; read)
  open import StemSeven.Cyclic120 using (module Chart)
  import BilinearCalculation
  import ThirteenComplete
  import TwelfthStable

  private
    module Two = Chart 1 (G 2 13) (second 13) using (period)
    module Thirteen = Chart 2 (G 13 2) (ThirteenComplete.spectrum 2) using (period)

  module By2 = Pair 17 30 (S₊∙ 17) (read 2 13 13) (read 13 2 3) (from-base 15 0)
    using (agrees; by-left; by-right; product)
  private module Z2 = BilinearCalculation.For By2.by-right By2.by-left By2.agrees using (consecutive)
  abstract
    zero-2 : (x : fst (G 2 13)) (y : fst (G 13 2)) → By2.product x y ≡ zero-class 15 0
    zero-2 x y = Z2.consecutive 2 x y (Two.period x) (Thirteen.period y)

  module By13 = Pair 28 30 (S₊∙ 17) (read 13 2 2) (read 2 13 25) (from-base 15 0)
    using (agrees; by-left; by-right; product)
  private module Z13 = BilinearCalculation.For By13.by-right By13.by-left By13.agrees
  abstract
    zero-13 : (x : fst (G 13 2)) (y : fst (G 2 13)) → By13.product x y ≡ zero-class 15 0
    zero-13 x y = Z13.consecutive' 2 x y (Thirteen.period x) (Two.period y)

  module By3 = Pair 18 30 (S₊∙ 17) (read 3 12 12) (read 12 3 5) (from-base 15 0)
    using (agrees; by-left; by-right; product)
  private module Z3 = BilinearCalculation.For By3.by-right By3.by-left By3.agrees using (zero-right)
  abstract
    zero-3 : (x : fst (G 3 12)) (y : fst (G 12 3)) → By3.product x y ≡ zero-class 15 0
    zero-3 = Z3.zero-right (TwelfthStable.section 3)

  module By12 = Pair 27 30 (S₊∙ 17) (read 12 3 3) (read 3 12 23) (from-base 15 0)
    using (agrees; by-left; by-right; product)
  private module Z12 = BilinearCalculation.For By12.by-right By12.by-left By12.agrees using (zero-left)
  abstract
    zero-12 : (x : fst (G 12 3)) (y : fst (G 3 12)) → By12.product x y ≡ zero-class 15 0
    zero-12 = Z12.zero-left (TwelfthStable.section 3)

  module By4 = Pair 19 30 (S₊∙ 17) (read 4 11 11) (read 11 4 7) (from-base 15 0)
    using (agrees; by-left; by-right; product)
  private module Z4 = BilinearCalculation.For By4.by-right By4.by-left By4.agrees using (zero-left)
  abstract
    zero-4 : (x : fst (G 4 11)) (y : fst (G 11 4)) → By4.product x y ≡ zero-class 15 0
    zero-4 = Z4.zero-left (fourth 11)

  module By11 = Pair 26 30 (S₊∙ 17) (read 11 4 4) (read 4 11 21) (from-base 15 0)
    using (agrees; by-left; by-right; product)
  private module Z11 = BilinearCalculation.For By11.by-right By11.by-left By11.agrees using (zero-right)
  abstract
    zero-11 : (x : fst (G 11 4)) (y : fst (G 4 11)) → By11.product x y ≡ zero-class 15 0
    zero-11 = Z11.zero-right (fourth 11)

  module By5 = Pair 20 30 (S₊∙ 17) (read 5 10 10) (read 10 5 9) (from-base 15 0)
    using (agrees; by-left; by-right; product)
  private module Z5 = BilinearCalculation.For By5.by-right By5.by-left By5.agrees using (zero-left)
  abstract
    zero-5 : (x : fst (G 5 10)) (y : fst (G 10 5)) → By5.product x y ≡ zero-class 15 0
    zero-5 = Z5.zero-left (fifth 10)

  module By10 = Pair 25 30 (S₊∙ 17) (read 10 5 5) (read 5 10 19) (from-base 15 0)
    using (agrees; by-left; by-right; product)
  private module Z10 = BilinearCalculation.For By10.by-right By10.by-left By10.agrees using (zero-right)
  abstract
    zero-10 : (x : fst (G 10 5)) (y : fst (G 5 10)) → By10.product x y ≡ zero-class 15 0
    zero-10 = Z10.zero-right (fifth 10)

  -- The inner factor of ν² takes stem nine into the zero twelfth stem.
  open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
  open import Cubical.Foundations.Equiv using (retEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StableStems.Range using (module Stem)
  open import StableStems.TwoValues using (module Cyclic)
  open import StableStems.SixthProducts using (marked-product)
  open import SuspensionComposition using (iterate; raise; module Post)
  open import SectionMarkings using (on-classes)
  open import ReadSuspensions using (on-map; on-class)
  open import LowProducts using (ν; ν²)
  open import FifteenSpectrumSigns using (module SixLeft; module SixRight; six-sign)
  open IsGroupHom

  private
    module A = GroupStr (snd (G 15 0))
    module Six = Cyclic 0 (sixth 9) (class 6 9 ν²) (sixth-at-one 9) using (coefficient; expand)
    f = raise 10 7 9 (ν 3)
    h = raise 13 10 9 (ν 6)
    abstract
      factors : fst (fst (read 6 9 9)) (class 6 9 ν²) ≡ ∣ f ∘∙ h ∣₂
      factors = cong (fst (iterate 13 7 9)) (retEq (fst (from-base 6 9)) ∣ ν² ∣₂ ∙ sym marked-product)
        ∙ Post.natural 13 10 7 (ν 3) 9 ∣ ν 6 ∣₂
        ∙ cong (fst (π'∘∙Hom 22 f)) (on-map 13 10 9 (ν 6))

      inside : (g : Stem.Representative 9 0) → ∣ h ∘∙ raise 19 10 12 g ∣₂ ≡ 1π' 32
      inside g = isContr→isProp (TwelfthStable.stable 6) _ _

      vanish : (y : fst (G 9 6)) → SixLeft.product (class 6 9 ν²) y ≡ A.1g
      vanish = on-classes 9 6 (λ y → SixLeft.product (class 6 9 ν²) y ≡ A.1g)
        (λ _ → A.is-set _ _) λ g →
        SixLeft.evaluate (class 6 9 ν²) (class 9 6 g) (f ∘∙ h) (raise 19 10 11 g)
          factors (on-class 19 10 11 (from-base 9 6) g)
        ∙ cong (image 15 0) (cong ∣_∣₂ (∘∙-assoc f h (raise 19 10 12 g))
          ∙ cong (fst (π'∘∙Hom 31 f)) (inside g) ∙ pres1 (snd (π'∘∙Hom 31 f)))
        ∙ pres1 (snd (from-base 15 0))

  abstract
    zero-6 : (x : fst (G 6 9)) (y : fst (G 9 6)) → SixLeft.product x y ≡ A.1g
    zero-6 x y = let n = pos (Six.coefficient x) in
      cong (fst (SixLeft.by-right y)) (Six.expand x)
      ∙ homPresℤ· (SixLeft.by-right y) (class 6 9 ν²) n
      ∙ cong (n ℤ[ G 15 0 ]·_) (vanish y) ∙ rUnitℤ· (G 15 0) n

    zero-9 : (x : fst (G 9 6)) (y : fst (G 6 9)) → SixRight.product x y ≡ A.1g
    zero-9 x y = six-sign y x ∙ zero-6 y x

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.TwoValues using (module Cyclic)
open import StemThree.FiniteFamilyBound using (ImageBound; image-via; image-postcompose; Bound)
open import SpectrumCharts using (G; class; from-base; first; first-at-one; seventh; seventh-at-one)
open SpectrumCharts.Products using (image)
open import ThreeByThree using (send; Period)
open import SectionMarkings using (module At)
open import FourteenthDescent using (Stable)
open import FifteenSpectrumSigns
open FifteenSpectrumZero
open import FifteenSigma using (octonionic; sigma-bar; sigma-eta)
import EighthClassification as Eight
import FifteenEta as Eta
import MarkedSigmaSquare as Square
import CyclicAxes
import BilinearCalculation
open IsGroupHom

H = G 15 0
mapη : GroupHom Stable H
mapη = compGroupHom Eta.product (At.to-section 15 0)

module One = Cyclic 0 (first 14) Eta.hopf (first-at-one 14) using (coefficient; expand)
module Seven = Cyclic 238 (seventh 8) octonionic (seventh-at-one 8)
module Axes = CyclicAxes.With 0 0 (Eight.spectrum 7)
private
  module A = GroupStr (snd H)
  module B = GroupStr (snd Stable)
  module E = BilinearCalculation.For EtaLeft.by-right EtaLeft.by-left EtaLeft.agrees using (left)
  module F = BilinearCalculation.For SigmaLeft.by-right SigmaLeft.by-left SigmaLeft.agrees using (left)
  module S = Axes.Map (SigmaLeft.by-left octonionic) using (second)

  abstract
    read : (y : fst (G 8 7)) → SigmaLeft.product octonionic y ≡
      pos (Axes.j y) ℤ[ H ]· fst mapη Square.value
    read y = SigmaLeft.agrees octonionic y ∙ S.second
      (sym (SigmaLeft.agrees octonionic Axes.left)
        ∙ cong (SigmaLeft.product octonionic) (cong (image 8 7) Eight.first) ∙ sigma-bar)
      (sym (SigmaLeft.agrees octonionic Axes.right)
        ∙ cong (SigmaLeft.product octonionic) (cong (image 8 7) Eight.second) ∙ sigma-eta) y

eta-factor : fst (G 1 14) → fst (G 14 1) → fst Stable
eta-factor x y = pos (One.coefficient x) ℤ[ Stable ]· At.down 14 1 y

sigma-factor : fst (G 7 8) → fst (G 8 7) → fst Stable
sigma-factor x y = pos (Seven.coefficient x) ℤ[ Stable ]· (pos (Axes.j y) ℤ[ Stable ]· Square.value)

abstract
  eta : (x : fst (G 1 14)) (y : fst (G 14 1)) →
    EtaLeft.product x y ≡ fst mapη (eta-factor x y)
  eta x y = E.left {Eta.hopf} (One.coefficient x) (One.expand x) y
    ∙ cong (pos (One.coefficient x) ℤ[ H ]·_)
      (cong (EtaLeft.product Eta.hopf) (sym (At.section 14 1 y)) ∙ Eta.evaluate (At.down 14 1 y))
    ∙ sym (homPresℤ· mapη _ (pos (One.coefficient x)))

  sigma : (x : fst (G 7 8)) (y : fst (G 8 7)) →
    SigmaLeft.product x y ≡ fst mapη (sigma-factor x y)
  sigma x y = F.left {octonionic} (Seven.coefficient x) (Seven.expand x) y
    ∙ cong (pos (Seven.coefficient x) ℤ[ H ]·_)
      (read y ∙ sym (homPresℤ· mapη Square.value (pos (Axes.j y))))
    ∙ sym (homPresℤ· mapη _ (pos (Seven.coefficient x)))

-- All ordered pairs of strictly positive degrees summing to fifteen.
data Inputs : Type₀ where
  p₁ : fst (G 1 14) → fst (G 14 1) → Inputs
  p₂ : fst (G 2 13) → fst (G 13 2) → Inputs
  p₃ : fst (G 3 12) → fst (G 12 3) → Inputs
  p₄ : fst (G 4 11) → fst (G 11 4) → Inputs
  p₅ : fst (G 5 10) → fst (G 10 5) → Inputs
  p₆ : fst (G 6 9) → fst (G 9 6) → Inputs
  p₇ : fst (G 7 8) → fst (G 8 7) → Inputs
  p₈ : fst (G 8 7) → fst (G 7 8) → Inputs
  p₉ : fst (G 9 6) → fst (G 6 9) → Inputs
  p₁₀ : fst (G 10 5) → fst (G 5 10) → Inputs
  p₁₁ : fst (G 11 4) → fst (G 4 11) → Inputs
  p₁₂ : fst (G 12 3) → fst (G 3 12) → Inputs
  p₁₃ : fst (G 13 2) → fst (G 2 13) → Inputs
  p₁₄ : fst (G 14 1) → fst (G 1 14) → Inputs

multiply : Inputs → fst H
multiply (p₁ x y) = EtaLeft.product x y
multiply (p₂ x y) = By2.product x y
multiply (p₃ x y) = By3.product x y
multiply (p₄ x y) = By4.product x y
multiply (p₅ x y) = By5.product x y
multiply (p₆ x y) = SixLeft.product x y
multiply (p₇ x y) = SigmaLeft.product x y
multiply (p₈ x y) = SigmaRight.product x y
multiply (p₉ x y) = SixRight.product x y
multiply (p₁₀ x y) = By10.product x y
multiply (p₁₁ x y) = By11.product x y
multiply (p₁₂ x y) = By12.product x y
multiply (p₁₃ x y) = By13.product x y
multiply (p₁₄ x y) = EtaRight.product x y

factor : Inputs → fst Stable
factor (p₁ x y) = eta-factor x y
factor (p₁₄ x y) = eta-factor y x
factor (p₇ x y) = sigma-factor x y
factor (p₈ x y) = sigma-factor y x
factor _ = B.1g

insert : fst Stable → Inputs
insert x = p₁ Eta.hopf (image 14 1 x)

abstract
  factors : (a : Inputs) → multiply a ≡ fst mapη (factor a)
  factors (p₁ x y) = eta x y
  factors (p₂ x y) = zero-2 x y ∙ sym (pres1 (snd mapη))
  factors (p₃ x y) = zero-3 x y ∙ sym (pres1 (snd mapη))
  factors (p₄ x y) = zero-4 x y ∙ sym (pres1 (snd mapη))
  factors (p₅ x y) = zero-5 x y ∙ sym (pres1 (snd mapη))
  factors (p₆ x y) = zero-6 x y ∙ sym (pres1 (snd mapη))
  factors (p₇ x y) = sigma x y
  factors (p₈ x y) = sigma-sign y x ∙ sigma y x
  factors (p₉ x y) = zero-9 x y ∙ sym (pres1 (snd mapη))
  factors (p₁₀ x y) = zero-10 x y ∙ sym (pres1 (snd mapη))
  factors (p₁₁ x y) = zero-11 x y ∙ sym (pres1 (snd mapη))
  factors (p₁₂ x y) = zero-12 x y ∙ sym (pres1 (snd mapη))
  factors (p₁₃ x y) = zero-13 x y ∙ sym (pres1 (snd mapη))
  factors (p₁₄ x y) = eta-sign y x ∙ eta y x

  realizes : (x : fst Stable) → multiply (insert x) ≡ fst mapη x
  realizes = Eta.evaluate

  period : (a : Inputs) → Period 2 H (multiply a)
  period a = cong (pos 2 ℤ[ H ]·_) (factors a)
    ∙ send {n = 2} (At.to-section 15 0) _ (Eta.period (factor a))

  closed : (a b : Inputs) → multiply a A.· multiply b ≡ multiply (insert (factor a B.· factor b))
  closed a b = cong₂ A._·_ (factors a) (factors b) ∙ sym (pres· (snd mapη) _ _)
    ∙ sym (realizes _)

  bound : ImageBound 4 multiply
  bound = image-via multiply (fst mapη) (λ a → T.∣ factor a , sym (factors a) ∣₁)
    (image-postcompose (fst Eta.product) (image 15 0) Eta.bound)

  exact : (y : fst H) → (T.∥ Σ[ a ∈ Inputs ] multiply a ≡ y ∥₁ → isInIm mapη y)
    × (isInIm mapη y → T.∥ Σ[ a ∈ Inputs ] multiply a ≡ y ∥₁)
  exact y = T.map (λ { (a , p) → factor a , sym (factors a) ∙ p })
    , T.map (λ { (x , p) → insert x , realizes x ∙ p })
