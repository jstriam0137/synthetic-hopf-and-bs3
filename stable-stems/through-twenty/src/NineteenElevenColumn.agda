{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module NineteenElevenColumn where

-- W₁₁ factors through ν₁₈. The remaining composition is in the
-- twelfth stable stem, so the whole attaching column vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (module StableRight; ν)
import JamesGap
import JamesInvariant
import NullHopf
import TenthDetection
import TwelfthStable
import EighteenElevenMono as Previous
open ST using (∣_∣₂)
open IsGroupHom

module Eleven = JamesInvariant.James 9 27 (1 , refl) (0 , refl)
private module Column = JamesGap.At 9 27 using (module Current; mono)
P₁₁ = Column.Current.attaching
E₁₁ = Eleven.E
H₁₂ = Eleven.H

abstract
  zero : (x : π' 30 (S₊∙ 21)) → isInKer P₁₁ x
  zero = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    let pre = StableRight.precompose 9 10 g (S₊∙ 11)
        post = π'∘∙Hom 29 (σ 2)
        h = cong (fst pre) NullHopf.at-eleven ∙ cong ∣_∣₂ (∘∙-assoc (σ 2) (ν 13) g)
          ∙ cong (fst post) (isContr→isProp (TwelfthStable.stable 4) ∣ ν 13 ∘∙ g ∣₂ (1π' 30)) ∙ pres1 (snd post)
    in cong (fst pre) (sym TenthDetection.Whitehead.eleven)
      ∙ homPresℤ· pre NullHopf.s₁₁ (pos 3)
      ∙ cong (pos 3 ℤ[ π'Gr 29 (S₊∙ 11) ]·_) h ∙ rUnitℤ· _ (pos 3)

  injective : isInjective E₁₁
  injective = Column.mono (1 , refl) (0 , refl) zero

  onto : isSurjective H₁₂
  onto x = Eleven.exact-P x (Previous.zero x)
