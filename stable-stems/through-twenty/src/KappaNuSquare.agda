{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaNuSquare where

-- The two successive Sq⁴ readings above d₀ detect the integral
-- product κν² in stem twenty. A ν*ν lift clears the only possible
-- earlier obstruction. This also removes the boundary from the
-- last observation in stem twenty into stem nineteen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isPropIsInjective)
open import BinaryTowerLES using (V; module Op)
open import TowerEstimate using (Tower; step; end)
open import StableTower
open import StableProfiles
open import HopfWitnesses using (ν₆₀; nu60)
open import NuStarNu using (ν₆₂; ν₆₃; nu63)
open import KappaNuSphere using (Y; κν)
import StemSeven.EtaPre as Pre
import StableTimeline
import StableHopfReadings
import AdamsDoubleReadout as Read
import FourteenDepth
import KappaNuAxis
import KappaNuStable
import TowerProductProjection
import SphericalBoundary
import RestrictRow
import HopfRow
open ST using (∣_∣₂)
open IsGroupHom

X = V 65 (S₊∙ 46)
by-nu : GroupHom Y X
by-nu = Pre.With.At.by ν₆₂ (S₊∙ 46)
κν² : fst X
κν² = fst by-nu κν

module Over (t : T₁₂) where
  open StableTimeline.Over t
  f₁ = B₀.proj 65
  f₂ = compGroupHom (B₁.proj 65) f₁
  f₃ = compGroupHom (B₂.proj 65) f₂
  f₄ = compGroupHom (B₃.proj 65) f₃
  f₅ = compGroupHom (B₄.proj 65) f₄
  f₆ = compGroupHom (B₅.proj 65) f₅
  a₆ = ∣ o₆ (7 , tt) ∣₂
  module L = C₆.Axis (7 , tt) using (r)
  private
    module A = StableHopfReadings.Over.KappaNu t ν₆₀ using (lifts)
    module B = TowerProductProjection.By 62 65 ν₆₃ using (natural)
    module H = D₆.Single (7 , tt) tt using (onto)
    module K = KappaNuAxis.Over t using (f₄; survives)
    prefix : Tower X₀
    prefix = step P0 45 o₀ (step P1 44 o₁ (step P2 43 o₂ (step P3 42 o₃ (step P4 41 o₄ end))))

  abstract
    marked : T.∥ Σ[ u ∈ (S₊∙ 66 →∙ X₆) ] Read.At.Reads 64 u a₆ × (fst f₆ ∣ u ∣₂ ≡ κν²) ∥₁
    marked = T.rec T.squash₁ (λ { (v , nz) → T.rec T.squash₁ (λ { (w , hit , e) →
      T.map (λ { (u , live , d) → u , live ,
        cong (λ z → fst f₅ ∣ z ∣₂) d ∙ B.natural prefix ∣ w ∣₂
        ∙ cong (fst by-nu) (cong (λ z → fst K.f₄ ∣ z ∣₂) e
          ∙ KappaNuStable.Over.read-nu t v (K.survives v nz)) })
        (HopfRow.Step.AtMap.Given.lifts P5 39 X₅ o₅ (6 , tt) 26 4 (R6 7)
          ν₆₃ a₆ (2 , refl) refl tt refl (R₆′.incidence (snd t₆) (7 , tt)) nu63 w hit) })
      (A.lifts nu60 v nz) }) (FourteenDepth.Over.hit t KappaNuStable.odd)

    mono : isInjective (B₆.proj 64)
    mono = T.rec (isPropIsInjective _) (λ { (u , nz , _) →
      D₆.injects 64 (H.onto ∣ u ∣₂ nz) }) marked

    injective : isInjective f₅
    injective x p = D₄.vacant 65 tt _ (NuStarNu.Over.mono t _
      (D₂.vacant 65 tt _ (D₁.vacant 65 tt _ (D₀.vacant 65 tt _ p))))

    sees : (x : π' 66 X₆) → isInKer f₆ x → isInKer L.r x
    sees x p = invisible x (injective _ p)
      where
      invisible : (v : π' 66 X₆) → isInKer (B₅.proj 65) v → isInKer L.r v
      invisible = SphericalBoundary.At.on-kernel 65 B₅.S.q a₆ (R₆′.boundary (7 , tt))
        (R₆′.incidence (snd t₆) (7 , tt)) (RestrictRow.AtLayer.on-sphere P5 39 26 (R6 7) tt)

abstract
  nonzero : ¬ (κν² ≡ 1π' 66)
  nonzero h = T.rec Empty.isProp⊥ (λ t → T.rec Empty.isProp⊥ (λ { (u , nz , p) →
    nz (Over.sees t ∣ u ∣₂ (p ∙ h)) }) (Over.marked t)) exists₁₂

  period : Op.twice X κν² ≡ 1π' 66
  period = sym (pres· (snd by-nu) κν κν) ∙ cong (fst by-nu) KappaNuStable.period ∙ pres1 (snd by-nu)
