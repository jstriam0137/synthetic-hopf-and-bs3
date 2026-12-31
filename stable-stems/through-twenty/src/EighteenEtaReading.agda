{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenEtaReading where

-- The second binary class is the η multiple of the canonical
-- filtration-nine generator in stem seventeen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StableProfiles
open import StableTower
open import HopfWitnesses using (η₆₂; eta62-bound; eta62-witness)
open import NuStarPrimary using (A; module P)
open import NuStarStable using (G₁₈)
open import KappaNuSphere using (Y)
import StemSeven.EtaPre as Pre
import AdamsDoubleReadout as Read
import StableTimeline
import EighteenTail
import EighteenBinary as Binary
import SeventeenFiltrationLine as Line
import SeventeenTailInjection
import RaisedHopf
import HopfRow
import HopfReader
open ST using (∣_∣₂)

η₆₃ : S₊∙ 64 →∙ S₊∙ 63
η₆₃ = suspMap 62 η₆₂
private
  abstract
    test : HopfReader.At.Detects 63 2 64 η₆₃
    test = RaisedHopf.At.detects 62 61 2 η₆₂ eta62-bound eta62-witness 0 (1 , refl)
by-eta : GroupHom Y G₁₈
by-eta = Pre.With.At.by η₆₂ (S₊∙ 46)
product : fst G₁₈
product = fst by-eta Line.generator
axis : fst A
axis = fst P.binary product

private
  module E = Pre.With η₆₂ using (module At; commute)
  module Walk (X : Pointed₀) (p : GroupHom (π'Gr 62 X) Y) (q : GroupHom (π'Gr 63 X) G₁₈) where
    Law = (v : π' 63 X) → fst q (fst (E.At.by X) v) ≡ fst by-eta (fst p v)
    abstract
      next : {Z : Pointed₀} (r : Z →∙ X) → Law →
        (v : π' 63 Z) → fst q (fst (π'∘∙Hom 63 r) (fst (E.At.by Z) v)) ≡
          fst by-eta (fst p (fst (π'∘∙Hom 62 r) v))
      next r law v = cong (fst q) (E.commute r v) ∙ law (fst (π'∘∙Hom 62 r) v)

module Over (t : T₁₂) where
  open StableTimeline.Over t
  a = ∣ o₁₀ (1 , tt) ∣₂

  private
    module S = SeventeenTailInjection.Over t
    module L = C₉.Axis (1 , tt) using (r)
    module R₁₀′ = Step₁₀.M.B (x₉ t₉) using (incidence)
    g₁ = B₀.proj 63
    g₂ = compGroupHom (B₁.proj 63) g₁
    g₃ = compGroupHom (B₂.proj 63) g₂
    g₄ = compGroupHom (B₃.proj 63) g₃
    g₅ = compGroupHom (B₄.proj 63) g₄
    g₆ = compGroupHom (B₅.proj 63) g₅
    g₇ = compGroupHom (B₆.proj 63) g₆
    g₈ = compGroupHom (B₇.proj 63) g₇
    g₉ = compGroupHom (B₈.proj 63) g₈

    abstract
      read : (g : S₊∙ 63 →∙ X₉) → ¬ isInKer L.r ∣ g ∣₂ →
        T.∥ Σ[ u ∈ (S₊∙ 64 →∙ X₁₀) ] Read.At.Reads 62 u a ×
          (B₉.S.projection ∘∙ u ≡ g ∘∙ η₆₃) ∥₁
      read = HopfRow.Step.AtMap.Given.lifts P9 35 X₉ o₉ (1 , tt) 28 2 (R10 1)
        η₆₃ a (0 , refl) refl tt refl (R₁₀′.incidence (snd t₁₀) (1 , tt)) test

      by : Walk.Law X₉ S.f₉ g₉
      by = Walk.next X₈ S.f₈ g₈ B₈.S.projection
        (Walk.next X₇ S.f₇ g₇ B₇.S.projection
          (Walk.next X₆ S.f₆ g₆ B₆.S.projection
            (Walk.next X₅ S.f₅ g₅ B₅.S.projection
              (Walk.next X₄ S.f₄ g₄ B₄.S.projection
                (Walk.next X₃ S.f₃ g₃ B₃.S.projection
                  (Walk.next X₂ S.f₂ g₂ B₂.S.projection
                    (Walk.next X₁ S.f₁ g₁ B₁.S.projection (E.commute B₀.S.projection))))))))

      point : (v : π' 63 X₉) → ¬ isInKer L.r v → fst S.f₉ v ≡ Line.generator →
        T.∥ Σ[ u ∈ (S₊∙ 64 →∙ X₁₀) ] Read.At.Reads 62 u a ×
          (fst g₉ (fst (B₉.proj 63) ∣ u ∣₂) ≡ product) ∥₁
      point = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → T.squash₁))
        λ g live e → T.map
          (λ { (u , nz , p) → u , nz , cong (λ z → fst g₉ ∣ z ∣₂) p
            ∙ by ∣ g ∣₂ ∙ cong (fst by-eta) e }) (read g live)

  abstract
    marked : T.∥ Σ[ u ∈ (S₊∙ 64 →∙ X₁₀) ] Read.At.Reads 62 u a ×
      (fst g₉ (fst (B₉.proj 63) ∣ u ∣₂) ≡ product) ∥₁
    marked = T.rec T.squash₁ (λ { (v , live , e) → point v live e })
      (Line.on t Line.generator Line.late)
