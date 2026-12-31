{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeSeventhSphere where

-- The seventh boundary on a sphere in degree 60 cannot contribute
-- to the normalized z-coordinate.  The input reach is exactly
-- FourteenMooreAxes.Over.D.reach in the closed sphere tower.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import StableTower using (T₁₂; x₃)

open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import Cubical.Algebra.Group.Morphisms using (isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import TwentyRelativeDomain using (P; R)
import StableTimeline
import TwentyRelativeStage
import TwentyRelativePull
import TwentyRelativeInclusion
import TwentyRelativeColumn
import RestrictRow
import FibreSphereKernel
import ProbeSphereReduction
open ST using (∣_∣₂)

module Over (t : T₁₂) where
  open StableTimeline.Over t using (t₃; t₄; X₃; X₄; X₅; o₃; o₄; module B₂; module B₃; module B₄)
  open TwentyRelativeInclusion.On false X₃ o₃ using (module C; α; φ; formula)
  private
    ready = fst (snd (snd (x₃ t₃)))
    presented = snd (snd (snd (x₃ t₃)))
    module R₀ = TwentyRelativeStage.At false X₃ o₃ ready presented using (module W; Realization)
    module A = TwentyRelativeColumn.E using (expression)

  Reach = (u : π' 60 X₃) → isInKer (B₂.proj 59) u →
    isInIm (compGroupHom (B₄.proj 59) (B₃.proj 59)) u
  module At (v : R₀.Realization) where
    z = fst (v (3 , tt))
    b = C.p ∘∙ C.projection
    private
      module P₀ = TwentyRelativePull.Over.At false X₃ o₃ ready presented α φ formula (snd t₄) v
        using (reads)
      module Kernel = FibreSphereKernel.Over.At C.F.q 60 z (A.expression 18 (R 3)) using (module Given)
      module T₀ = R₀.W.R 60 (23 , refl) using (module High; boundary)
      module D = Kernel.Given (cong T₀.High.pull (sym (snd (v (3 , tt)))) ∙ T₀.boundary ∣ z ∣₂)
        (RestrictRow.AtLayer.on-sphere P 41 18 (R 3) tt) using (vanishes)
      module E = ProbeSphereReduction.Over (isConnectedSubtr 3 41 (fst ready)) C.projection z D.vanishes
        using (agree)

      u = B₄.S.projection
      d = compGroupHom (B₄.proj 59) (B₃.proj 59)
      abstract
        early : (g : S₊∙ 60 →∙ X₅) → ∣ b ∘∙ (φ ∘∙ (u ∘∙ g)) ∣₂ ≡ fst d ∣ g ∣₂
        early g = ProbeSphereReduction.point (isConnectedSubtr 3 41 (fst ready))
          _ (B₃.S.projection ∘∙ (u ∘∙ g)) refl

        late : (g : S₊∙ 60 →∙ X₅) → ∣ z ∘∙ (φ ∘∙ (u ∘∙ g)) ∣₂ ≡ 0ₕ∙ 60
        late g = cong ∣_∣₂ (sym (∘∙-assoc z φ (u ∘∙ g)))
          ∙ cong (coHomFun∙ 60 (u ∘∙ g)) (P₀.reads (3 , tt))
          ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60)
            (funExt λ y i → snd (fst g y) i (3 , tt)))

    abstract
      vanishes : Reach → (a : S₊∙ 60 →∙ C.next) → ∣ B₂.S.projection ∘∙ (b ∘∙ a) ∣₂ ≡ 1π' 60 →
        ∣ z ∘∙ a ∣₂ ≡ 0ₕ∙ 60
      vanishes reach a h = T.rec (ST.squash₂ _ _) (λ { (x , e) → read x e })
        (reach ∣ b ∘∙ a ∣₂ h)
        where
        read : (x : π' 60 X₅) → fst d x ≡ ∣ b ∘∙ a ∣₂ → ∣ z ∘∙ a ∣₂ ≡ 0ₕ∙ 60
        read = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
          (λ g r → E.agree a (φ ∘∙ (u ∘∙ g)) (sym (early g ∙ r)) ∙ late g)
