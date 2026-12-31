{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenElevenMono where

-- For the first axis use W₁₁σ₂₁ from the preceding stem.
-- For ε use the low representative on S⁷ and ν₇ ε₁₀ = 0.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective; isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (module StableRight; ν)
open import SuspensionComposition using (iterate; module Post)
import JamesGap
import NullHopf
import TenthDetection

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; compGroupHom)
open import StableStems.Range using (module Stem)
open import BinaryQuotientTest using (exchange)
open import Epsilon using (ε; detect)
open import HopfProducts using (η₁₇)
import EighthClassification as Eight
import EighthStem as Cone
import BinaryQuotientTest as Test
import SeventeenElevenMono as Previous
import NuEpsilon
import HopfKernel.Brunerie
import Cubical.Foundations.HLevels
import EtaSigma
open import ReadSuspensions using (on-map)
open import SuspensionOffsets using (later)
open import IndexedSuspensions using (module Maps)
open ST using (∣_∣₂)
open IsGroupHom

module Eleven = JamesGap.At 9 26 using (module Current; E; mono)
E₁₁ = Eleven.E
P = Eleven.Current.attaching
up = iterate 17 9 11
Q = compGroupHom up P
private
  module Axis = Test.At 0 (compGroupEquiv exchange Eight.stable) using (module Compare)
  module W = HopfKernel.Brunerie.Critical 9 using (w)
  f = SuspensionComposition.raise 16 9 11 (σ 1)
  g = SuspensionComposition.raise 17 16 11 η₁₇
  pre = StableRight.precompose 1 25 g (S₊∙ 11)

  abstract
    first : isInKer Q Eight.ση
    first = cong (fst P) (Post.natural 17 16 9 (σ 1) 11 ∣ η₁₇ ∣₂
        ∙ cong (fst (π'∘∙Hom 28 f)) (on-map 17 16 11 η₁₇))
      ∙ cong ∣_∣₂ (sym (∘∙-assoc W.w f g))
      ∙ cong (fst pre) (Previous.zero ∣ f ∣₂) ∙ pres1 (snd pre)

    move : ν 13 ≡ SuspensionComposition.raise 9 6 11 (ν 2)
    move = Maps.unpack 20 17 _ _ (later 3 2 11 (ν 0))

    epsilon : isInKer Q ε
    epsilon = expand (fst up ε)
      (cong (λ f → fst (π'∘∙Hom 28 f) (fst up ε)) move
      ∙ sym (Post.natural 17 9 6 (ν 2) 11 ε)
      ∙ cong (fst (iterate 17 6 11)) NuEpsilon.product ∙ pres1 (snd (iterate 17 6 11)))
      where
      expand : (x : π' 29 (S₊∙ 21)) → isInKer (π'∘∙Hom 28 (ν 13)) x → isInKer P x
      expand = ST.elim (λ x → isProp→isSet (Cubical.Foundations.HLevels.isPropΠ λ _ → ST.squash₂ _ _))
        λ g t →
          let pre = StableRight.precompose 8 11 g (S₊∙ 11)
              post = π'∘∙Hom 28 (σ 2)
              h = cong (fst pre) NullHopf.at-eleven ∙ cong ∣_∣₂ (∘∙-assoc (σ 2) (ν 13) g)
                ∙ cong (fst post) t ∙ pres1 (snd post)
          in cong (fst pre) (sym TenthDetection.Whitehead.eleven)
            ∙ homPresℤ· pre NullHopf.s₁₁ (pos 3)
            ∙ cong (pos 3 ℤ[ π'Gr 28 (S₊∙ 11) ]·_) h ∙ rUnitℤ· _ (pos 3)

  module Compare = Axis.Compare Cone.i₊ Q
    (cong (fst Cone.i₊) Eight.second ∙ EtaSigma.killed) (cong (fst Q) Eight.second ∙ first) using (zero)

abstract
  zero : (x : π' 29 (S₊∙ 21)) → isInKer P x
  zero x = cong (fst P) (sym (secEq (fst (Stem.stabilize 8 11)) x))
    ∙ Compare.zero ε (λ t → Cone.Cone.double-nonzero (sym detect ∙ t)) epsilon
      (invEq (fst (Stem.stabilize 8 11)) x)

  injective : isInjective E₁₁
  injective = Eleven.mono (2 , refl) (1 , refl) zero
