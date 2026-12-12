{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module ThirdMixedCubicEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (coHomGr; coHomFun; coHomMorph; _+ₕ_; -ₕ_; -ₖ_)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_; _⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (-ₕDistᵣ)
import Cubical.HITs.Pushout as P
open import SixRimCalibration using (SameSign)
import JamesRimPrimaryLift as J₂
import JamesRimFiniteStage as J₃
import ThirdJamesFiniteNull as Fin
import ThirdMixedCupBoundary as B
import ThirdConeCohomology as U
import JamesThirdDegreeSix as Six
import JamesThreeLetterProduct as Words
import RelativeMixedCup as M

private
  three : {X : Type₀} → coHom 6 X → coHom 6 X
  three x = x +ₕ (x +ₕ x)
  wordQ = Words.quadratic ∘ Words.as-words
  cubic = Words.cubic ∘ Words.as-words
  at-frame = coHomFun 6 B.frame
  at-cap = coHomFun 6 B.collapse
  cutoff : typ J₂.stage → B.Cone
  cutoff = P.inr
  restrict₄ : (a b : B.Cone → coHomK 4) →
    ST.∣ (a ∘ cutoff) ∣₂ ≡ ST.∣ (b ∘ cutoff) ∣₂ → ST.∣ a ∣₂ ≡ ST.∣ b ∣₂
  restrict₄ a b p = Iso.inv ST.PathIdTrunc₀Iso
    (PT.map (λ q → B.agree₄ a b (funExt⁻ q)) (Iso.fun ST.PathIdTrunc₀Iso p))

QuadraticCalibration = SameSign (coHomGr 4 (typ J₂.stage))
  ST.∣ wordQ ∘ fst Fin.include ∣₂ ST.∣ (λ x → Tr.∣ fst J₂.collapse x ∣ₕ) ∣₂

module Evaluate (f : S₊∙ 5 →∙ J₂.Q.fib) (over : (s : S₊ 5) → fst (fst f s) ≡ B.α s)
  (h : M.Trivialization) (ext : M.Extension h) (d : U.Top → coHomK 6)
  (desc : (w : typ J₃.three) → d (U.embed w) ≡ cubic w) where
  private
    module V = B.ForLift f over
    module E = V.Evaluate h ext
    q-class = ST.∣ V.quadratic ∣₂
    l-class = ST.∣ B.linear ∣₂
    w-class = ST.∣ (wordQ ∘ B.frame) ∣₂

  disk-class = ST.∣ (d ∘ U.top-sphere) ∣₂
  functional-class = ST.∣ B.deloop E.evaluation ∣₂

  private
    disk-on-cone : at-cap (three disk-class) ≡ l-class ⌣ w-class
    disk-on-cone = cong three (cong ST.∣_∣₂ (funExt λ x →
       cong d (sym (funExt⁻ U.frame-collapse x)) ∙ desc (B.frame x)))
      ∙ sym (cong at-frame Six.stage-cup)

    mixed-on-cone : at-cap functional-class ≡ l-class ⌣ q-class
    mixed-on-cone = cong ST.∣_∣₂ (sym E.boundary-evaluation)

  -- The two sides are now H⁶-classes on the top *sphere*.
  triple-evaluation : QuadraticCalibration →
    SameSign (coHomGr 6 (S₊ 6)) (three disk-class) functional-class
  triple-evaluation (inl p) = inl (U.collapse-mono (three disk-class) functional-class
    (disk-on-cone ∙ cong (l-class ⌣_) (restrict₄ (wordQ ∘ B.frame) V.quadratic p) ∙ sym mixed-on-cone))
  triple-evaluation (inr p) = inr (U.collapse-mono (three disk-class) (-ₕ functional-class)
    (disk-on-cone ∙ cong (l-class ⌣_) (restrict₄ (wordQ ∘ B.frame) (λ x → -ₖ V.quadratic x) p)
      ∙ sym (-ₕDistᵣ 2 4 l-class q-class) ∙ cong -ₕ_ (sym mixed-on-cone)
      ∙ sym (IsGroupHom.presinv (snd (coHomMorph 6 B.collapse)) functional-class)))
