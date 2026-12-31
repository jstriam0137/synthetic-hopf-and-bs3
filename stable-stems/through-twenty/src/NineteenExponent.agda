{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenExponent where

-- The c₂ representative has period at most four. The rest of
-- the tower in stem nineteen is confined to three final stages.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat.Base using (ℕ; suc)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import DyadicPowers using (module Op)
open import TowerEstimate using (Separated)
open import TowerImage using (Zero; module Through)
open import DyadicPowers using (dyadic; natural)
open import StableTower
open import StableProfiles
open import HigherBinary using (module Stem19)
open import SeparatedQuotients using (bounded)
open import BarSigmaOrder using (X; S; four)
import BarSigmaAxis
import DyadicPowers
import StableTimeline
import StableDivision
import ObservationExact
open ST using (∣_∣₂)
open IsGroupHom

A = Stem19.K
module P = Stem19.Sphere 25

private
  module M = DyadicPowers.At (Group→AbGroup X (π'-comm 63 {A = S})) using (mul; step)
  module L = GroupStr (snd Stem19.L) using (1g)

module For {G : Group₀} (f : GroupHom X G) (sep : Separated f) where
  h : ℕ → GroupHom X G
  h k = compGroupHom (M.mul k) f
  private
    abstract
      step : {D H : Group₀} (k : ℕ) (p : GroupHom D H) (q : GroupHom H X) →
        ((x : fst H) → isInIm p (Op.twice H x)) →
        Zero (compGroupHom (compGroupHom p q) (h k)) →
        Zero (compGroupHom q (h (suc k)))
      step k p q lifts z x = T.rec (Op.is-set G _ _) (λ { (u , e) →
        cong (fst f) (sym (M.step k (fst q x)))
        ∙ cong (fst (h k)) (sym (pres· (snd q) x x) ∙ cong (fst q) (sym e)) ∙ z u }) (lifts x)

  module Over (t : T₁₂) where
    open StableTimeline.Over t
    module D₉ = ObservationExact.At P9 36 X₉ o₉
    module D₁₀ = ObservationExact.At P10 35 X₁₀ o₁₀
    module D₁₁ = ObservationExact.At P11 34 X₁₁ o₁₁
    p₁ = B₀.proj 64
    p₂ = compGroupHom (B₁.proj 64) p₁
    p₃ = compGroupHom (B₂.proj 64) p₂
    p₄ = compGroupHom (B₃.proj 64) p₃
    p₅ = compGroupHom (B₄.proj 64) p₄
    p₆ = compGroupHom (B₅.proj 64) p₅
    p₇ = compGroupHom (B₆.proj 64) p₆
    p₈ = compGroupHom (B₇.proj 64) p₇
    p₉ = compGroupHom (B₈.proj 64) p₈
    p₁₀ = compGroupHom (B₉.proj 64) p₉
    p₁₁ = compGroupHom (B₁₀.proj 64) p₁₀
    p₁₂ = compGroupHom (B₁₁.proj 64) p₁₁
    module R₃ = C₃.Axis (9 , tt) using (r; kernel; dichotomy)
    module U = Through.Axis (B₃.proj 64) (compGroupHom p₃ (h 3)) R₃.r (R₃.kernel tt)

    abstract
      late : Zero (compGroupHom p₉ (h 3))
      late = step 2 (B₉.proj 64) p₉ (D₉.doubled 63)
        (step 1 (B₁₀.proj 64) p₁₀ (D₁₀.doubled 63)
          (step 0 (B₁₁.proj 64) p₁₁ (D₁₁.doubled 63)
            (sep p₁₂ (StableDivision.positive t 18 (1 , refl)))))

      middle : Zero (compGroupHom p₄ (h 3))
      middle = Through.descend (B₄.proj 64) (compGroupHom p₄ (h 3)) (C₄.all 64 tt)
        (Through.descend (B₅.proj 64) (compGroupHom p₅ (h 3)) (C₅.all 64 tt)
          (Through.descend (B₆.proj 64) (compGroupHom p₆ (h 3)) (C₆.all 64 tt)
            (Through.descend (B₇.proj 64) (compGroupHom p₇ (h 3)) (C₇.all 64 tt)
              (Through.descend (B₈.proj 64) (compGroupHom p₈ (h 3)) (C₈.all 64 tt) late))))

      all : Zero (h 3)
      all = T.rec (isPropΠ λ _ → Op.is-set G _ _) (λ { (v , nz , m) →
        Through.descend (B₀.proj 64) (h 3) (C₀.all 64 tt)
          (Through.descend (B₁.proj 64) (compGroupHom p₁ (h 3)) (C₁.all 64 tt)
            (Through.descend (B₂.proj 64) (compGroupHom p₂ (h 3)) (C₂.all 64 tt)
              (U.descend-one middle ∣ v ∣₂
                (cong (fst f) (cong (Op.twice X) (four (fst p₃ ∣ v ∣₂)
                  (subst BarSigmaOrder.InBracket (cong ∣_∣₂
                    (∘∙-assoc B₀.S.projection B₁.S.projection (B₂.S.projection ∘∙ v))) m))
                  ∙ GroupStr.·IdR (snd X) _) ∙ pres1 (snd f))
                (R₃.dichotomy ∣ v ∣₂ nz)))) }) (BarSigmaAxis.Over.represent t)

  abstract
    exponent : (x : fst X) → dyadic G 3 (fst f x) ≡ Op.1g G
    exponent x = sym (natural f 3 x) ∙ T.rec (Op.is-set G _ _) (λ t → Over.all t x) exists₁₂

sep : Separated P.binary
sep = bounded 4 P.binary (λ x → Stem19.exponent (fst P.binary x))
abstract
  exponent : (x : fst A) → dyadic A 3 x ≡ Op.1g A
  exponent x = sym (cong (dyadic A 3) (cong fst (retEq (fst P.chart) (x , L.1g))))
    ∙ For.exponent P.binary sep (fst P.put x)
