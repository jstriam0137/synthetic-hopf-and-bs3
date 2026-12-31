{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenRimReadings where

-- H₁₆ descends through E₁₆, detects W₁₇η by η², and vanishes
-- on W₁₆η². A lift of the latter one sphere lower reads η³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableSecond using (second-stem)
open import LowProducts using (η)
open import SuspensionComposition using (iterate)
open import MuProduct using (module Right)
open import WhiteheadReadout using (module TwoCases)
open import SeventeenRimColumns
open import SixteenRimLift using (g; Live)
import SixteenRimLift as Rim
import SixteenRimColumn as Third
import SixteenEtaNotDouble
import SeventeenSection as S
import SeventeenEtaColumns as Marks
import JamesInvariant
import JamesDifferential
import ParityAndQuotient
open ST using (∣_∣₂)
open IsGroupHom

module A = TwoCases (second-stem 23)
module B = TwoCases (second-stem 25)
module N₁₅ = JamesInvariant.With 12 27 (10 , refl) (9 , refl) (η 25) (9 , refl) (8 , refl)
  using (natural)
module N₁₆ = JamesInvariant.With 13 28 (12 , refl) (11 , refl) (η 26) (11 , refl) (10 , refl)
cube = pos 12 ℤ[ Third.F ]· Third.U.generator

module Before = JamesInvariant.James 12 27 (10 , refl) (9 , refl) using (E; H; Y; exact)

private
  abstract
    blocked : (x : π' 30 (S₊∙ 14)) → fst S.E₁₅ (fst Before.E x) ≡ g → Empty.⊥
    blocked = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → Empty.isProp⊥))
      SixteenEtaNotDouble.obstruction

    low : (x : fst Before.Y) → fst S.E₁₅ x ≡ g → fst Before.H x ≡ A.one
    low x p = Sum.rec (λ z → Empty.rec (T.rec Empty.isProp⊥
      (λ { (v , t) → blocked v (cong (fst S.E₁₅) t ∙ p) }) (Before.exact x z)))
      (λ q → q) (A.cases (fst Before.H x))

    first : (x : fst S.A₁₆) → fst S.E₁₆ x ≡ S.w →
      fst H₁₆ (fst (Right.by-η (S₊∙ 16) 29) x) ≡ B.one
    first x p = N₁₆.natural x ∙ cong (fst (Right.by-η (S₊∙ 29) 27)) (S.value x p)
      ∙ sym Marks.square25

abstract
  lift-high : T.∥ Σ[ x ∈ fst A₁₆ ] (fst E₁₆ x ≡ wη) × (fst H₁₆ x ≡ B.one) ∥₁
  lift-high = T.map (λ { (v , t) → fst (Right.by-η (S₊∙ 16) 29) v ,
    Marks.commute16 v ∙ cong (fst (Right.by-η (S₊∙ 17) 30)) t , first v t }) (S.onto S.w)

  lift-low : Live → T.∥ Σ[ x ∈ fst A₁₅ ] (fst E₁₅ x ≡ wη²) × (fst H₁₅ x ≡ cube) ∥₁
  lift-low h = T.map (λ { (v , t) → fst (Right.by-η (S₊∙ 15) 28) v ,
    Marks.commute15 v ∙ cong (fst (Right.by-η (S₊∙ 16) 29)) t ,
    N₁₅.natural v ∙ cong (fst (Right.by-η (S₊∙ 27) 26)) (low v t)
      ∙ Marks.cube }) (Rim.At.lift h)

module From (h : Live) where
  abstract
    same : (x : fst A₁₆) → isInKer E₁₆ x → isInKer H₁₆ x
    same x p = T.rec (ST.squash₂ _ _) (Sum.rec
      (λ z → cong (fst H₁₆) z ∙ pres1 (snd H₁₆))
      (λ z → T.rec (ST.squash₂ _ _) (λ { (v , t , _) →
        cong (fst H₁₆) (z ∙ sym t) ∙ Fifteen.suspends v }) (lift-low h))) (sixteen x p)

  module D = JamesDifferential.Along.Onto E₁₆ H₁₆ same onto
  parity = D.hom

  abstract
    detects : fst parity wη ≡ B.one
    detects = T.rec (ST.squash₂ _ _) (λ { (v , q , e) →
      cong (fst parity) (sym q) ∙ D.triangle v ∙ e }) lift-high

    nonzero : ¬ (wη ≡ 1π' 34)
    nonzero p = B.live (sym detects ∙ cong (fst parity) p ∙ pres1 (snd parity))

    unique : (x : fst A₁₇) → isInKer E₁₇ x → isInKer parity x → x ≡ 1π' 34
    unique x p q = T.rec (ST.squash₂ _ _) (Sum.rec (λ z → z) (λ z → Empty.rec
      (B.live (sym detects ∙ cong (fst parity) (sym z) ∙ q)))) (seventeen x p)

  module With (cover : isSurjective double)
      (cancel : (x : fst A₁₇) → isInKer double x → isInKer E₁₇ x) where
    module Split = ParityAndQuotient.At double parity B.one B.cases cover
      (λ x p → unique x (cancel x p)) T.∣ wη ,
        cong (fst (iterate 34 17 1)) killed₁₇ ∙ pres1 (snd (iterate 34 17 1)) ,
        (λ z → B.live (sym detects ∙ z)) ∣₁
