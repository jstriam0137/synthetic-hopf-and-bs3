{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NuStarNu where

-- The h₂²h₄ reading is obtained by composing a ν* representative
-- with one more quaternionic Hopf map. It detects a class in
-- stem twenty-one and eliminates the first possible boundary
-- into stem twenty.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
import Cubical.Algebra.Group.Properties
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isPropIsInjective; isInjective→isMono)
open import BinaryTowerLES using (V; module Op)
open import TowerEstimate using (Tower; step; end)
open import StableTower
open import StableProfiles
open import HopfWitnesses using (ν)
open import SuspensionComposition using (raise)
open import NuStarStable using (G₁₈; InBracket)
open import NuStarPrimary using (module P)
open import NuStarChoice using (ν*; represents)
open import HigherBinary using (module Stem18)
import StemSeven.EtaPre as Pre
import CayleyDicksonPointedProjection as Quaternionic
import StemThree.SphereThomSqFour as Four
import StableTimeline
import AdamsDoubleReadout as Read
import DoubledSigmaEvery
import TowerProductProjection
import BinaryCoordinate
import EighteenTail
import HopfReader
import HopfRow
import RaisedHopf
open ST using (∣_∣₂)
open IsGroupHom

S = S₊∙ 46
X = V 66 S
ν₆₂ : S₊∙ 65 →∙ S₊∙ 62
ν₆₂ = raise 6 3 58 ν
ν₆₃ : S₊∙ 66 →∙ S₊∙ 63
ν₆₃ = raise 6 3 59 ν
ν₆₄ : S₊∙ 67 →∙ S₊∙ 64
ν₆₄ = raise 6 3 60 ν
by-nu : GroupHom G₁₈ X
by-nu = Pre.With.At.by ν₆₃ S
ν*ν : fst X
ν*ν = fst by-nu (fst P.put ν*)

private
  module Q = Quaternionic.Q.Hopf.Uniform
  module N = RaisedHopf.At 6 3 4 ν ≤-refl (Four.Family.witness Q.family Q.northChart Q.totalEquiv)
    using (detects)

abstract
  nu63 : HopfReader.At.Detects 63 4 66 ν₆₃
  nu63 = N.detects 58 (3 , refl)

  nu64 : HopfReader.At.Detects 64 4 67 ν₆₄
  nu64 = N.detects 59 (3 , refl)

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (t₃; X₀; o₀; module B₀; module C₀; module D₀; o₁; module B₁; module C₁; module D₁; X₂; o₂;
     module B₂; module C₂; module D₂; X₃; o₃; module B₃; module C₃; module D₃; module R₃′; h₁)
  f₁ = B₀.proj 66
  f₂ = compGroupHom (B₁.proj 66) f₁
  f₃ = compGroupHom (B₂.proj 66) f₂
  a₃ = ∣ o₃ (10 , tt) ∣₂
  module L = C₃.Axis (10 , tt) using (r)
  private
    module A = BinaryCoordinate.Positive 65 P3 42 X₃ o₃ (o₃ (10 , tt)) (D₃.null (10 , tt))
      using (double)
    module B = TowerProductProjection.By 63 66 ν₆₄ using (natural)
    module H = D₃.Single (10 , tt) tt using (onto)
    prefix : Tower X₀
    prefix = step P0 45 o₀ (step P1 44 o₁ end)

  abstract
    marked : (v : fst G₁₈) → InBracket v →
      T.∥ Σ[ u ∈ (S₊∙ 67 →∙ X₃) ] Read.At.Reads 65 u a₃ × (fst f₃ ∣ u ∣₂ ≡ fst by-nu v) ∥₁
    marked v m = T.rec T.squash₁ (λ { (w , hit , e) → T.map
      (λ { (u , nz , p) → u , nz , cong (λ z → fst f₂ ∣ z ∣₂) p
        ∙ B.natural prefix ∣ w ∣₂ ∙ cong (fst by-nu) e })
      (HopfRow.Step.AtMap.Given.lifts P2 42 X₂ o₂ (9 , tt) 24 4 (R3 10)
        ν₆₄ a₃ (2 , refl) refl tt refl (R₃′.incidence (snd t₃) (10 , tt)) nu64 w hit) })
      (DoubledSigmaEvery.Nu.detect t v m)

    mono : isInjective (B₃.proj 65)
    mono = T.rec (isPropIsInjective _) (λ { (x , m , _) →
      T.rec (isPropIsInjective _) (λ { (u , nz , _) →
        D₃.injects 65 (H.onto ∣ u ∣₂ nz) }) (marked x m) }) represents

    injective : isInjective f₃
    injective x p = D₂.vacant 66 tt _ (D₁.vacant 66 tt _ (D₀.vacant 66 tt _ p))

    outside : (v : fst G₁₈) → InBracket v → (x : fst X) →
      ¬ (fst by-nu v ≡ Op.twice X x)
    outside v m x d = T.rec Empty.isProp⊥ (λ { (u , nz , e) →
      T.rec Empty.isProp⊥ (λ { (y , p) → T.rec Empty.isProp⊥ (λ { (z , q) →
        T.rec Empty.isProp⊥ (λ { (r , s) →
          nz (cong (fst L.r) (isInjective→isMono f₃ injective {x = ∣ u ∣₂}
            {y = Op.twice (V 66 X₃) r} (e ∙ d ∙ cong (Op.twice X)
              (sym (cong (fst f₂) s ∙ cong (fst f₁) q ∙ p)) ∙ sym (pres· (snd f₃) r r)))
            ∙ A.double r) }) (C₂.all 66 tt z) }) (C₁.all 66 tt y) }) (C₀.all 66 tt x) })
      (marked v m)

private
  module U = GroupStr (snd G₁₈)
  module W = GroupStr (snd X)
  module L = GroupStr (snd Stem18.L)

abstract
  nonzero : ¬ (ν*ν ≡ W.1g)
  nonzero z = T.rec2 Empty.isProp⊥ (λ { t (v , m , e) →
    let a = fst P.put ν*
        x = v U.· U.inv a
        p = pres· (snd P.binary) v (U.inv a) ∙ cong₂ (GroupStr._·_ (snd Stem18.K)) e
          (presinv (snd P.binary) a ∙ cong (GroupStr.inv (snd Stem18.K))
            (cong fst (retEq (fst P.chart) (ν* , L.1g)))) ∙ GroupStr.·InvR (snd Stem18.K) ν*
    in T.rec Empty.isProp⊥ (λ { (y , _ , q) → Over.outside t v m (fst by-nu y)
      (sym (W.·IdR _) ∙ cong (fst by-nu v W.·_) (sym
        (presinv (snd by-nu) a ∙ cong W.inv z ∙ Cubical.Algebra.Group.Properties.GroupTheory.inv1g X))
      ∙ sym (pres· (snd by-nu) v (U.inv a)) ∙ cong (fst by-nu) (sym q)
      ∙ pres· (snd by-nu) y y) }) (EighteenTail.d₀ x p) }) exists₁₂ represents
