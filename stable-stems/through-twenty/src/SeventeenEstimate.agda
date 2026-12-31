{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenEstimate where

-- Seven possible binary factors reduce to four, in filtrations
-- 3, 5, 8 and 9. The missed lift in stem 16 excludes filtration 4.
-- Above κν, the lifts of the two successive doubles read nonzero
-- at stages 6 and 7 but have zero image on the sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import StemThree.FiniteFamilyBound using (ImageBound; Bound; isPropImageBound)
open import StemThree.GroupImageBound using (extension-from-lift)
open import AdamsAugmentation using (module TwoValues)
open import BinaryTowerLES using (V; module Op)
open import TowerEstimate using (Separated)
open import StableProfiles
open import StableTower
import StableTimeline
import StableDivision
import TowerPrimary
import LayerOrder
import InvisibleAxis as Axis
import SixteenDifferential
open ST using (∣_∣₂)
open IsGroupHom

module Over (t : T₁₂) where
  open StableTimeline.Over t
  module A = SixteenDifferential.Over t
  f₀ = idGroupHom {G = V 62 X₀}
  f₁ = B₀.proj 62
  f₂ = compGroupHom (B₁.proj 62) f₁
  f₃ = compGroupHom (B₂.proj 62) f₂
  f₄ = compGroupHom (B₃.proj 62) f₃
  f₅ = compGroupHom (B₄.proj 62) f₄
  f₆ = compGroupHom (B₅.proj 62) f₅
  f₇ = compGroupHom (B₆.proj 62) f₆
  f₈ = compGroupHom (B₇.proj 62) f₇
  f₉ = compGroupHom (B₈.proj 62) f₈
  private
    module L₄ = C₄.Axis (5 , tt) using (r; kernel)
    module L₆ = C₆.Axis (6 , tt) using (r; kernel; dichotomy)
    module L₇ = C₇.Axis (4 , tt) using (r; kernel; dichotomy)

    module S = TwoValues 63

  abstract
    lift₄ : A.M.Missing → isSurjective (B₄.proj 62)
    lift₄ h x = L₄.kernel tt x (zero (S.cases (fst L₄.r x)))
      where
      zero : isInKer L₄.r x ⊎ (fst L₄.r x ≡ S.S.generator) → isInKer L₄.r x
      zero (inl z) = z
      zero (inr p) = T.rec (ST.squash₂ _ _) (λ { (v , e , miss) →
        Empty.rec (miss T.∣ Op.1g (V 61 X₇) , pres1 (snd A.M.f)
          ∙ sym (D₄.injects 61 (D₄.Single.onto (5 , tt) tt x
            (λ z → S.S.nonzero (sym p ∙ z))) v e) ∣₁) }) h

    skip : A.A.Source → ImageBound 4 (fst f₈) → ImageBound 4 (fst f₆)
    skip s bound = T.rec prop (λ { (u , nz , e) → T.rec prop (λ { (v , live , p) →
      let z = cong (fst f₅) p ∙ cong (fst f₄) e ∙ pres1 (snd f₄)
      in T.rec prop (λ { (w , hit , q) →
        Axis.At.remove (B₆.proj 62) f₆ L₆.r (L₆.kernel tt) ∣ v ∣₂ z (L₆.dichotomy ∣ v ∣₂ live)
          (Axis.At.remove (B₇.proj 62) f₇ L₇.r (L₇.kernel tt) ∣ w ∣₂
            (cong (fst f₆) q ∙ pres· (snd f₆) ∣ v ∣₂ ∣ v ∣₂
              ∙ cong (Op.twice (V 62 X₀)) z ∙ unit)
            (L₇.dichotomy ∣ w ∣₂ hit) bound) }) (A.A.D.step₆ v live) }) (A.A.D.step₅ u nz) }) s
      where
      prop : isProp (ImageBound 4 (fst f₆))
      prop = isPropImageBound 4 (fst f₆)
      unit : Op.twice (V 62 X₀) (Op.1g (V 62 X₀)) ≡ Op.1g (V 62 X₀)
      unit = GroupStr.·IdR (snd (V 62 X₀)) (Op.1g (V 62 X₀))

    late : Separated f₀ → ImageBound 4 (fst f₈)
    late sep = TowerPrimary.count-at (StableTimeline.Suffix.tower₈ t) 60 (StableDivision.positive t 16 (3 , refl)) f₈
      (λ j → sep (compGroupHom j f₈))

    middle : Separated f₀ → A.A.Source → A.M.Missing → ImageBound 8 (fst f₄)
    middle sep s h = Axis.At.descend (B₄.proj 62) f₄ (lift₄ h)
      (extension-from-lift f₅ (B₅.F.A→B 62) {m = 2} {n = 4}
        (fst (B₅.proj 62)) (λ l u → TowerPrimary.capacity (LayerOrder.At.bound P5 40 62) l
          (λ i → fst (B₅.F.A→B 62) (u i))) (B₅.F.Ker-A→B⊂Im-fib→A 62) (skip s (late sep)))

    bound : Separated f₀ → A.A.Source → A.M.Missing → Bound 16 (fst (V 62 X₀))
    bound sep s h = Axis.At.descend (B₀.proj 62) f₀ (C₀.all 62 tt)
      (Axis.At.descend (B₁.proj 62) f₁ (C₁.all 62 tt)
        (Axis.At.descend (B₂.proj 62) f₂ (C₂.all 62 tt)
          (extension-from-lift f₃ (B₃.F.A→B 62) {m = 2} {n = 8}
            (fst (B₃.proj 62)) (λ l u → TowerPrimary.capacity (LayerOrder.At.bound P3 42 62) l
              (λ i → fst (B₃.F.A→B 62) (u i))) (B₃.F.Ker-A→B⊂Im-fib→A 62) (middle sep s h))))
