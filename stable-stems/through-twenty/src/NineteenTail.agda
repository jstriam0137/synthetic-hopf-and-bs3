{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenTail where

-- The two last boundaries from stem twenty vanish. Even if the
-- remaining one is nonzero, the long class retains order at least
-- four and the bar-sigma class lies outside its cyclic subgroup.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import BinaryTowerLES using (V; module Op)
open import StableTower
import StableTimeline

private module NineteenLift where
  -- Detection modulo eighth powers in filtration nine. The projections
  -- at stages four, five and six are handled separately,
  -- so only a single kernel remains to test in degree twenty.
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer; isInjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom; isInjective→isMono)
  open import DivisibleKernel using (Divides; module Along)
  open import DyadicPowers using (dyadic; natural)
  open import StableProfiles
  import NineteenDoubles
  import BinaryCoordinate
  import AdamsDoubleReadout as Read
  import DoubleMarks
  open ST using (∣_∣₂)
  open IsGroupHom

  module Over (t : T₁₂) where
    open StableTimeline.Over t using (X₉; o₉; module B₉; X₁₀; module B₁₀; X₁₁; o₁₁; h₁)
    open NineteenDoubles.Over t
    X = V 64 X₉
    Y = V 64 X₁₀
    Z = V 64 X₁₁
    p = B₉.proj 64
    q = B₁₀.proj 64
    r = compGroupHom q p
    Mark : fst X → Type
    Mark x = ¬ isInKer L₉.r x
    private
      R = V 64 (EM∙ ℤ/2 65)
      module B = GroupStr (snd R)
      module V₉ = BinaryCoordinate.Positive 63 P9 36 X₉ o₉ (o₉ (2 , tt)) (D₉.null (2 , tt))
        using (double)
      module V₁₁ = BinaryCoordinate.Positive 63 P11 34 X₁₁ o₁₁ (o₁₁ (1 , tt)) (D₁₁.null (1 , tt))
        using (double)
      module H = DoubleMarks.At 63 {X} using (step)

    abstract
      source : T.∥ Σ[ x ∈ fst X ] Mark x ∥₁
      source = T.map (λ { (v , nz) → ∣ v ∣₂ , nz }) hit

      shift : (x y : fst X) → Mark x → Mark (Op._·_ X x (GroupStr.inv (snd X) (Op.twice X y)))
      shift x y nz e = nz (GroupTheory.·CancelR R (B.inv (fst L₉.r (Op.twice X y)))
        (sym (pres· (snd L₉.r) x (GroupStr.inv (snd X) (Op.twice X y))
          ∙ cong (fst L₉.r x B.·_) (presinv (snd L₉.r) (Op.twice X y)))
          ∙ e ∙ sym (B.·InvR _)) ∙ V₉.double y)

      mono : isInjective r
      mono x e = D₁₀.vacant 64 tt x (D₉.vacant 64 tt _ e)

      fourth : (x : fst X) → Mark x → T.∥ Σ[ z ∈ fst Z ]
        (¬ isInKer L₁₁.r z) × (fst r z ≡ dyadic X 2 x) ∥₁
      fourth = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ u nz →
        T.map (λ { (w , live , d) → ∣ w ∣₂ , live , d })
          (H.step {X₁₀} {X₁₁} q p a₁₀ a₁₁ step₁₀ 1 ∣ u ∣₂
            (H.step {X₉} {X₁₀} p idGroupHom a₉ a₁₀ step₉ 0 ∣ u ∣₂ T.∣ u , nz , refl ∣₁))

      detects : (x : fst X) → Mark x → (y : fst X) → ¬ (dyadic X 2 x ≡ dyadic X 3 y)
      detects x nz y d = T.rec Empty.isProp⊥ (λ { (z , live , a) →
        T.rec Empty.isProp⊥ (λ { (u , e) → T.rec Empty.isProp⊥ (λ { (v , g) →
          live (cong (fst L₁₁.r) (isInjective→isMono r mono {x = z} {y = Op.twice Z v}
            (a ∙ d ∙ sym (pres· (snd r) v v ∙ cong (Op.twice X)
              (cong (fst p) g ∙ pres· (snd p) u u ∙ cong (Op.twice X) e)))) ∙ V₁₁.double v) })
          (D₁₀.doubled 63 u) }) (D₉.doubled 63 y) }) (fourth x nz)

open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer; isInjective; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom; compSurjective)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import DivisibleKernel using (Divides; module Along; module Compare)
open import DyadicPowers using (dyadic; natural; module At)
open import BarSigmaOrder using (X; InBracket)
open import FiniteKernelLift using (Family)

import BarSigmaLive
import BarSigmaAxis
import InvolutiveLift
import CosetFamilies as Fam
open ST using (∣_∣₂)
open IsGroupHom

module For {G : Group₀} (f : GroupHom X G) (d : Divides f) (t : T₁₂)
  (mono₅ : isInjective (StableTimeline.Over.B₅.proj t 64))
  (mono₆ : isInjective (StableTimeline.Over.B₆.proj t 64)) where
  open StableTimeline.Over t using
    (module B₀; module B₁; module B₂; module B₃; module D₃; module B₄; module C₄; o₅; module B₅;
     module C₅; X₆; o₆; module B₆; module C₆; X₇; module B₇; module C₇; module D₇; X₈; module B₈;
     module C₈; module D₈; X₉)
  open BarSigmaLive.For f d t using (f₃; d₃; sees; module R)
  module H = NineteenLift.Over t
  module M = At (Group→AbGroup H.X (π'-comm 63 {A = X₉}))
  f₄ = compGroupHom (B₃.proj 64) f₃
  p₅ = B₄.proj 64
  p₆ = compGroupHom (B₅.proj 64) p₅
  p₇ = compGroupHom (B₆.proj 64) p₆
  p₈ = compGroupHom (B₇.proj 64) p₇
  p₉ = compGroupHom (B₈.proj 64) p₈
  f₉ = compGroupHom p₉ f₄
  a = M.mul 1
  private
    module U = GroupStr (snd H.X) using (1g; inv)
    module V₀ = GroupStr (snd G)
    module C = Compare f₃ R.r sees using (equal)
    tail = compGroupHom p₉ (B₃.proj 64)

  abstract
    d₄ : Divides f₄
    d₄ = Along.ascend (B₃.proj 64) f₃ d₃ (D₃.doubled 63) (D₃.vacant 64 tt)

    onto : isSurjective p₉
    onto = compSurjective (B₈.proj 64) p₈ (C₈.all 64 tt)
      (compSurjective (B₇.proj 64) p₇ (C₇.all 64 tt)
        (compSurjective (B₆.proj 64) p₆ (C₆.all 64 tt)
          (compSurjective (B₅.proj 64) p₅ (C₅.all 64 tt) (C₄.all 64 tt))))

    two : (x : fst H.X) → isInKer p₉ x → Op.twice H.X x ≡ U.1g
    two x h = D₈.vacant 64 tt _ (pres· (snd (B₈.proj 64)) x x
      ∙ D₇.vacant 64 tt _ (pres· (snd (B₇.proj 64)) y y
        ∙ mono₆ _ (pres· (snd (B₆.proj 64)) z z
          ∙ mono₅ _ (pres· (snd (B₅.proj 64)) w w
            ∙ B₄.kernel 64 _ h))))
      where
      y : π' 65 X₈
      y = fst (B₈.proj 64) x
      z : π' 65 X₇
      z = fst (B₇.proj 64) y
      w : π' 65 X₆
      w = fst (B₆.proj 64) z

    long : (x : fst H.X) → H.Mark x → ¬ (Op.twice G (fst f₉ x) ≡ V₀.1g)
    long x nz z = T.rec Empty.isProp⊥ (λ { (v , e) → H.detects x nz v (sym e) })
      (InvolutiveLift.AlongMap.lift (π'-comm 63 {A = X₉}) p₉ f₄ d₄ onto two x
        (pres· (snd f₉) x x ∙ z))

    not-double : (x : fst H.X) → H.Mark x → (v : fst H.X) → ¬ (fst f₉ x ≡ fst f₉ (fst a v))
    not-double x nz v e = long _ (H.shift x v nz)
      (cong (Op.twice G) (pres· (snd f₉) x (U.inv (fst a v))
        ∙ cong₂ V₀._·_ e (presinv (snd f₉) (fst a v)) ∙ V₀.·InvR _) ∙ V₀.·IdR _)

    early : T.∥ Σ[ b ∈ fst X ] InBracket b × ((y : fst H.X) → ¬ (fst f b ≡ fst f₉ y)) ∥₁
    early = T.map (λ { (v , live , m) → ∣ BarSigmaAxis.Over.down t v ∣₂ , m ,
      λ y e → live (C.equal ∣ v ∣₂ (fst tail y) (cong (fst f) (cong ∣_∣₂
        (sym (∘∙-assoc B₀.S.projection B₁.S.projection (B₂.S.projection ∘∙ v)))) ∙ e)
        ∙ R.next (fst p₉ y)) }) (BarSigmaAxis.Over.represent t)

    four : (x : fst H.X) → H.Mark x → Fam.Family 4 f₉
    four x nz = Fam.Extend.double f₉ a x (not-double x nz) 2
      (Fam.Pair.two (compGroupHom a f₉) x (λ h → long x nz (sym (pres· (snd f₉) x x) ∙ h)))

    eight : T.∥ Family 8 (fst G) ∥₁
    eight = T.map2 (λ { (x , nz) (b , _ , outside) →
      Fam.Extend.double idGroupHom f₉ (fst f b) outside 4 (four x nz) }) H.source early
