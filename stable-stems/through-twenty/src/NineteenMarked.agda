{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenMarked where

module EtaReading where
  -- The filtration-ten reading of μη continues one stage higher.
  -- On the two-cell cone the competing Sq¹ summand disappears.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  import StemSeven.EtaPre as Pre
  open import StableProfiles
  open import StableTower
  open import HopfWitnesses using (η₆₂; eta62-bound; eta62-witness)
  open import EighteenEtaReading using (η₆₃; module Over)
  import AdamsDoubleReadout as Read
  import StableTimeline
  import NineteenDoubles
  import EighteenEtaReading as Prev
  import RaisedHopf
  import HopfReader
  import HopfRow
  open ST using (∣_∣₂)

  η₆₄ : S₊∙ 65 →∙ S₊∙ 64
  η₆₄ = suspMap 63 η₆₃
  by-eta = Pre.With.At.by η₆₃ (S₊∙ 46)
  product = fst by-eta Prev.product

  private
    abstract
      test : HopfReader.At.Detects 64 2 65 η₆₄
      test = RaisedHopf.At.detects 62 61 2 η₆₂ eta62-bound eta62-witness 1 (1 , refl)

    module E = Pre.With η₆₃ using (module At; commute)
    module Walk (X : Pointed₀) (p : GroupHom (π'Gr 63 X) (π'Gr 63 (S₊∙ 46)))
      (q : GroupHom (π'Gr 64 X) (π'Gr 64 (S₊∙ 46))) where
      Law = (v : π' 64 X) → fst q (fst (E.At.by X) v) ≡ fst by-eta (fst p v)
      abstract
        next : {Z : Pointed₀} (r : Z →∙ X) → Law →
          (v : π' 64 Z) → fst q (fst (π'∘∙Hom 64 r) (fst (E.At.by Z) v)) ≡
            fst by-eta (fst p (fst (π'∘∙Hom 63 r) v))
        next r law v = cong (fst q) (E.commute r v) ∙ law (fst (π'∘∙Hom 63 r) v)

  module At (t : T₁₂) where
    open StableTimeline.Over t
    open NineteenDoubles.Over t using (a₁₁)
    g₁ = B₀.proj 63
    g₂ = compGroupHom (B₁.proj 63) g₁
    g₃ = compGroupHom (B₂.proj 63) g₂
    g₄ = compGroupHom (B₃.proj 63) g₃
    g₅ = compGroupHom (B₄.proj 63) g₄
    g₆ = compGroupHom (B₅.proj 63) g₅
    g₇ = compGroupHom (B₆.proj 63) g₆
    g₈ = compGroupHom (B₇.proj 63) g₇
    g₉ = compGroupHom (B₈.proj 63) g₈
    g₁₀ = compGroupHom (B₉.proj 63) g₉
    r₁ = B₀.proj 64
    r₂ = compGroupHom (B₁.proj 64) r₁
    r₃ = compGroupHom (B₂.proj 64) r₂
    r₄ = compGroupHom (B₃.proj 64) r₃
    r₅ = compGroupHom (B₄.proj 64) r₄
    r₆ = compGroupHom (B₅.proj 64) r₅
    r₇ = compGroupHom (B₆.proj 64) r₆
    r₈ = compGroupHom (B₇.proj 64) r₇
    r₉ = compGroupHom (B₈.proj 64) r₈
    r₁₀ = compGroupHom (B₉.proj 64) r₉
    Marked = T.∥ Σ[ v ∈ (S₊∙ 65 →∙ X₁₁) ] Read.At.Reads 63 v a₁₁ ×
      (fst r₁₀ (fst (B₁₀.proj 64) ∣ v ∣₂) ≡ product) ∥₁

    private
      module R₁₁′ = Step₁₁.M.B (x₁₀ t₁₀) using (incidence)

      abstract
        by : Walk.Law X₁₀ g₁₀ r₁₀
        by = Walk.next X₉ g₉ r₉ B₉.S.projection
          (Walk.next X₈ g₈ r₈ B₈.S.projection
            (Walk.next X₇ g₇ r₇ B₇.S.projection
              (Walk.next X₆ g₆ r₆ B₆.S.projection
                (Walk.next X₅ g₅ r₅ B₅.S.projection
                  (Walk.next X₄ g₄ r₄ B₄.S.projection
                    (Walk.next X₃ g₃ r₃ B₃.S.projection
                      (Walk.next X₂ g₂ r₂ B₂.S.projection
                        (Walk.next X₁ g₁ r₁ B₁.S.projection (E.commute B₀.S.projection)))))))))

        point : (u : S₊∙ 64 →∙ X₁₀) → Read.At.Reads 62 u (Over.a t) →
          fst g₁₀ ∣ u ∣₂ ≡ Prev.product → Marked
        point u live e = T.map (λ { (v , nz , p) → v , nz ,
          cong (λ z → fst r₁₀ ∣ z ∣₂) p
            ∙ by ∣ u ∣₂ ∙ cong (fst by-eta) e })
          (HopfRow.Step.AtMap.Given.lifts P10 34 X₁₀ o₁₀ (1 , tt) 30 2 (R11 1)
            η₆₄ a₁₁ (0 , refl) refl tt refl (R₁₁′.incidence (snd t₁₁) (1 , tt)) test u live)

    abstract
      marked : Marked
      marked = T.rec T.squash₁ (λ { (v , live , e) → point v live e }) (Over.marked t)

module Live where
  -- A filtration-eleven detection cannot vanish under projection
  -- to the binary group. The kernel there is divisible.
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π')
  open import Cubical.Algebra.Group.Morphisms using (isInjective; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isPropIsInjective)
  open import DivisibleKernel using (Divides; module Along)
  open import StableProfiles
  open import StableTower
  open import NineteenExponent using (A; module P)
  open EtaReading using (product; module At)
  import StableTimeline
  import NineteenTail
  import NineteenDoubles
  import BarSigmaLive
  import KappaEtaToda
  import KappaNuSquare
  import TwentyFourfold
  import BinaryCoordinate
  open ST using (∣_∣₂)

  module Over (t : T₁₂) where
    open StableTimeline.Over t using
      (o₄; module B₄; module D₄; module D₇; module D₈; module B₉; module B₁₀; X₁₁; o₁₁; v₁₁; v₁₀; v₉)
    open NineteenDoubles.Over t using (module D₉; module D₁₀; module D₁₁; module L₁₁)
    open NineteenTail.For {G = A} P.binary BarSigmaLive.divides t
      (KappaEtaToda.Over.mono t) (KappaNuSquare.Over.mono t) using (f₉; p₉; f₄; d₄; onto)
    f₁₀ = compGroupHom (B₉.proj 64) f₉
    f₁₁ = compGroupHom (B₁₀.proj 64) f₁₀
    private
      module V₁₁ = BinaryCoordinate.Positive 63 P11 34 X₁₁ o₁₁ (o₁₁ (1 , tt)) (D₁₁.null (1 , tt))
        using (double)

      abstract
        mono₄ : isInjective (B₄.proj 64)
        mono₄ = T.rec (isPropIsInjective _) (λ { (v , nz) →
          D₄.injects 64 (D₄.Single.onto (8 , tt) tt ∣ v ∣₂ nz) }) (TwentyFourfold.Over.hit t)

        mono : isInjective p₉
        mono x e = D₈.vacant 64 tt _ (D₇.vacant 64 tt _
          (KappaNuSquare.Over.mono t _ (KappaEtaToda.Over.mono t _ (mono₄ _ e))))

        div₉ : Divides f₉
        div₉ = Along.ascend p₉ f₄ d₄ (λ y → onto _) mono

        div₁₀ : Divides f₁₀
        div₁₀ = Along.ascend (B₉.proj 64) f₉ div₉ (D₉.doubled 63) (D₉.vacant 64 tt)

    abstract
      div₁₁ : Divides f₁₁
      div₁₁ = Along.ascend (B₁₀.proj 64) f₁₀ div₁₀ (D₁₀.doubled 63) (D₁₀.vacant 64 tt)

      survives : (v : π' 65 X₁₁) → ¬ isInKer L₁₁.r v → ¬ isInKer f₁₁ v
      survives v live h = T.rec Empty.isProp⊥ (λ { (w , _ , e) →
        live (cong (fst L₁₁.r) (sym e) ∙ V₁₁.double w) }) (div₁₁ v h)

      nonzero : ¬ isInKer P.binary product
      nonzero h = T.rec Empty.isProp⊥ (λ { (v , nz , e) →
        survives ∣ v ∣₂ nz (cong (fst P.binary) e ∙ h) }) (At.marked t)

  abstract
    nonzero : ¬ isInKer P.binary product
    nonzero h = T.rec Empty.isProp⊥ (λ t → Over.nonzero t h) exists₁₂

-- A specified chart C₈ × C₂ for the binary part of stem nineteen.
-- The long axis is the projection of ⟨4ρ₂,8,3ν⟩, the short
-- axis the projection of ⟨σ²,η,ν⟩.
open import Cubical.Foundations.Prelude
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import DyadicPowers using (module Op; dyadic; natural)
open import NineteenExponent using (A; module P)
open import RhoNuBracket public using (four; period)
open RhoNuBracket.Choice public using (ξ; member)
open import NineteenExactAxis using (marked; module Given)
import BarSigmaChoice
import FifteenLongAxis

binary : fst A
binary = fst P.binary ξ

abstract
  read : fst P.put binary ≡ ξ
  read = P.read ξ T.∣ 3 , period ∣₁

  product : dyadic A 2 binary ≡ fst P.binary EtaReading.product
  product = sym (natural P.binary 2 ξ) ∙ cong (fst P.binary) four

  long : ¬ (dyadic A 2 binary ≡ Op.1g A)
  long e = Live.nonzero (sym product ∙ e)

private
  module L = FifteenLongAxis.Long.In 1 6 refl A BarSigmaChoice.binary marked using (independent)
  module Axis = Given (binary , L.independent binary long) using (chart; first; second)
open Axis public using (chart; first; second)
