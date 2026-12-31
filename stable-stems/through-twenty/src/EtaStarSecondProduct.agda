{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EtaStarSecondProduct where

-- Two successive Sq² entries over η* detect its second η product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import DyadicPowers using (module Op)
open import StableProfiles
open import StableTower
open import HopfWitnesses using (η₆₂; eta62; eta62-bound; eta62-witness)
open import NuStarPrimary using (A; module P)
import StableTimeline
import EighteenTail
import RaisedHopf
import HopfRow
import HopfReader
open ST using (∣_∣₂)

open import NuStarStable using (module ReadIn)
open import EtaStarChoice using (η*; member)
open import SeventeenEarlyAxes using (η*η)
open import EighteenEtaReading using (η₆₃; by-eta; axis)
open import TowerEstimate using (Tower; step; end)
import TowerProductProjection
import EtaStarDetectionAll
import EighteenEtaReading
import StableHopfReadings
import NuStarDoubles
import DivisibleKernel
import BinaryCoordinate

η*η² : fst A
η*η² = fst P.binary (fst by-eta η*η)

private
  abstract
    test : HopfReader.At.Detects 63 2 64 η₆₃
    test = RaisedHopf.At.detects 62 61 2 η₆₂ eta62-bound eta62-witness 0 (1 , refl)

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (t₄; X₀; o₀; module B₀; o₁; module B₁; o₂; X₃; o₃; X₄; o₄; module B₄; module D₄; module R₄′;
     X₅; module B₅; module B₆; module B₇; module B₈; module B₉; X₁₀; h₁)
  open EighteenTail.AtQuotient P.binary EighteenTail.d₀ EighteenTail.sep t
  open NuStarDoubles.Over t
  private
    module N = ReadIn.Over P.binary EighteenTail.d₀ t using (sees)
    module B = BinaryCoordinate.On 63 P4 41 X₄ o₄ (o₄ (6 , tt)) (D₄.null (6 , tt)) using (next)
    module F = DivisibleKernel.Compare f₄ L₄.r N.sees using (equal)
    module First = StableHopfReadings.Over.StarEta t η₆₂ using (lifts)
    module Second = HopfRow.Step.AtMap.Given P3 41 X₃ o₃ (7 , tt) 22 2 (R4 6)
      η₆₃ a₄ (0 , refl) refl tt refl (R₄′.incidence (snd t₄) (6 , tt)) using (lifts)
    two : Tower X₀
    two = step P0 45 o₀ (step P1 44 o₁ end)
    three : Tower X₀
    three = step P0 45 o₀ (step P1 44 o₁ (step P2 43 o₂ end))
    late : π' 64 X₁₀ → π' 64 X₅
    late v = fst (B₅.proj 63) (fst (B₆.proj 63) (fst (B₇.proj 63)
      (fst (B₈.proj 63) (fst (B₉.proj 63) v))))
  abstract
    witness : T.∥ Σ[ x ∈ π' 64 X₄ ] (¬ isInKer L₄.r x) × (fst f₄ x ≡ η*η²) ∥₁
    witness = T.rec T.squash₁ (λ { (v , nz , e) → T.rec T.squash₁ (λ { (u , hit , p) →
      T.map (λ { (w , live , q) → ∣ w ∣₂ , live ,
        (cong (λ z → fst f₃ ∣ z ∣₂) q
          ∙ cong (fst P.binary) (TowerProductProjection.By.natural 62 63 η₆₃ three ∣ u ∣₂)
          ∙ cong (λ z → fst P.binary (fst by-eta z))
            (cong (λ z → fst (B₀.proj 62) (fst (B₁.proj 62) ∣ z ∣₂)) p
              ∙ TowerProductProjection.By.natural 61 62 η₆₂ two ∣ v ∣₂
              ∙ cong (ST.map (_∘∙ η₆₂)) e)) }) (Second.lifts test u hit) })
        (First.lifts eta62 v nz) }) (EtaStarDetectionAll.Over.detect t η* member)

    early : (x : π' 64 X₅) → ¬ (η*η² ≡ fst f₅ x)
    early x e = T.rec Empty.isProp⊥ (λ { (w , live , p) →
      live (F.equal w (fst (B₄.proj 63) x) (p ∙ e) ∙ B.next x) }) witness

    separate : ¬ (η*η² ≡ axis)
    separate e = T.rec Empty.isProp⊥ (λ { (u , _ , p) → early (late ∣ u ∣₂)
      (e ∙ sym (cong (fst P.binary) p)) }) (EighteenEtaReading.Over.marked t)

    nonzero : ¬ (η*η² ≡ Op.1g A)
    nonzero e = T.rec Empty.isProp⊥ (λ { (w , live , p) → live (N.sees w (p ∙ e)) }) witness

abstract
  separate : ¬ (η*η² ≡ axis)
  separate e = T.rec Empty.isProp⊥ (λ t → Over.separate t e) exists₁₂

  nonzero : ¬ (η*η² ≡ Op.1g A)
  nonzero e = T.rec Empty.isProp⊥ (λ t → Over.nonzero t e) exists₁₂
