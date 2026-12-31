{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenTenProducts where

-- W₁₀η₁₉ is six times σ₁₀ν₁₇. The reverse null-Hopf
-- relation already kills σ₁₀ν₁₇ on the entire seventh stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import StableStems.Vanishing using (fifth-stem; fourth-stem)
open import LowProducts using (module StableRight; ν; η; η²; η²·η; module η²η)
open import SuspensionComposition using (iterate; module Post)
open import IndexedSuspension using (same)
import EtaSuspensionMarks as Marks
import CyclicComposition
import TenthSuspensions
import TenthKernels
import TenthDetection
import NullHopf
import MarkedNullHopf
open ST using (∣_∣₂)
open IsGroupHom

w = TenthSuspensions.Ten.J.W.w
s = σ 1 ∘∙ ν 12
square = η² 16
last-η = η 19
cube = square ∘∙ last-η

private
  module Product = CyclicComposition.At 7 11 (S₊∙ 17) 22 238
    (third-stem 12) (seventh-stem 11) (ν 12) (σ 11)
    (third-stem-at-one 12) (seventh-stem-at-one 11)

  abstract
    null : ∣ ν 12 ∘∙ σ 11 ∣₂ ≡ 1π' 27
    null = sym (Post.natural 21 14 11 (ν 7) 5 ∣ σ 6 ∣₂)
      ∙ cong (fst (iterate 21 11 5)) (NullHopf.other-order MarkedNullHopf.full)
      ∙ pres1 (snd (iterate 21 11 5))

abstract
  six : ∣ w ∘∙ η 16 ∣₂ ≡ pos 6 ℤ[ π'Gr 19 (S₊∙ 10) ]· ∣ s ∣₂
  six = sym TenthKernels.mark-ten ∙ sym TenthDetection.Whitehead.ten
    ∙ cong (pos 6 ℤ[ π'Gr 19 (S₊∙ 10) ]·_) NullHopf.at-ten

  killed : (x : π' 27 (S₊∙ 20)) → isInKer (π'∘∙Hom 26 s) x
  killed = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    cong ∣_∣₂ (∘∙-assoc (σ 1) (ν 12) g)
    ∙ cong (fst (π'∘∙Hom 26 (σ 1))) (Product.vanishes null (ν 12) g)
    ∙ pres1 (snd (π'∘∙Hom 26 (σ 1)))

  composite : (x : π' 27 (S₊∙ 20)) →
    isInKer (π'∘∙Hom 26 w) (fst (π'∘∙Hom 26 (η 16)) x)
  composite = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    let pre = StableRight.precompose 7 11 g (S₊∙ 10)
    in cong ∣_∣₂ (sym (∘∙-assoc w (η 16) g))
      ∙ cong (fst pre) six ∙ homPresℤ· pre ∣ s ∣₂ (pos 6)
      ∙ cong (pos 6 ℤ[ π'Gr 26 (S₊∙ 10) ]·_) (killed ∣ g ∣₂) ∙ rUnitℤ· _ (pos 6)

  twelve : pos 12 ℤ[ π'Gr 22 (S₊∙ 20) ]· ∣ ν 15 ∣₂ ≡ ∣ cube ∣₂
  twelve = sym (η²·η 15)
    ∙ cong ∣_∣₂ (cong₂ _∘∙_ (same 21 19 (η²η.left 15) square (Marks.left² 15))
      (same 22 21 (η²η.right 15) last-η (Marks.right² 15)))

  first-null : ∣ s ∘∙ square ∣₂ ≡ 1π' 22
  first-null = cong ∣_∣₂ (∘∙-assoc (σ 1) (ν 12) square)
    ∙ cong (fst (π'∘∙Hom 21 (σ 1))) (isContr→isProp (fifth-stem 10) ∣ ν 12 ∘∙ square ∣₂ (1π' 22))
    ∙ pres1 (snd (π'∘∙Hom 21 (σ 1)))

  last-null : ∣ last-η ∘∙ ν 18 ∣₂ ≡ 1π' 26
  last-null = isContr→isProp (fourth-stem 16) _ _
