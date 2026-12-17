{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesMixedFourteen where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (-ₕDistᵣ)
import Cubical.Cohomology.EilenbergMacLane.Base as H
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.WordCoordinates using (D₁; encode)
open import StemSeven.JamesPowers using (mul; right)
open import NineJamesPowers using (sextic)
open import SeventhDividedPower using (septic; seventh)
open import NineJamesCoefficient using (D₆)
open import JamesRestriction using (V)
open import CohomologyCoordinates
open import DividedCoordinates using (cup)
open import WordClasses using (module Step)
import StemSeven.LoopPower as L
import StemSeven.RimRunClasses as James
import BouquetCohomology as BC
import MixedProduct as P
import MixedExtension as Mixed
import CoefficientShift as Shift
import ChangeCoefficients as Change
import NineJamesCoefficient as Prev
import NineJamesCoordinates as R
import NineJamesComparison as Earlier
import FiveVanish

-- Degree fourteen is the mixed summand. Its multiplier is ±(7 · 15)
-- before change of coefficients, hence a unit over exponent two.
D₇ : coHom 14 L
D₇ = ST.∣ septic ∘ fst encode ∣₂

module Comparison (h : James.U →∙ James.V) (p : James.Agreement h)
  (A : AbGroup ℓ-zero) (two : (x : fst A) →
    pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where
  private
    module B = BC.On (fst h) A
    module F = P.On V A 14
    module Q = Prev.On h p
    open Q using (c)
    K = AbGroup→Group (H.coHomGr 14 A L)
    module M = GroupStr (snd K)
    kill = Change.On.ModTwo.double A 13 two L
    map : (coHomK-ptd 14 →∙ EM∙ A 14) → GroupHom (coHomGr 14 L) K
    map f = Change.On.Map.induced A 13 f L

    odd : (k : ℕ) (x : fst K) → pos (suc (k · 2)) ℤ[ K ]· x ≡ x
    odd zero x = M.·IdR x
    odd (suc k) x = cong (x M.·_) (cong (x M.·_) (odd k x) ∙ kill x) ∙ M.·IdR x

    abstract
      coefficient : (f : coHomK-ptd 14 →∙ EM∙ A 14) → fst (map f) (D₁ ⌣ c) ≡ fst (map f) D₇
      coefficient f = signed Q.twelve
        ∙ cong (fst (map f)) (right 2 12 15 D₁ D₆)
        ∙ homPresℤ· (map f) (D₁ ⌣ D₆) (pos 15) ∙ odd 7 (fst (map f) (D₁ ⌣ D₆))
        ∙ cong (fst (map f)) (seventh (fst encode))
        ∙ homPresℤ· (map f) D₇ (pos 7) ∙ odd 3 (fst (map f) D₇)
        where
        v : coHom 12 L
        v = mul 15 D₆
        signed : (c ≡ v) ⊎ (c ≡ -ₕ v) → fst (map f) (D₁ ⌣ c) ≡ fst (map f) (D₁ ⌣ v)
        signed (inl e) = cong (fst (map f)) (cong (D₁ ⌣_) e)
        signed (inr e) = cong (fst (map f)) (cong (D₁ ⌣_) e ∙ sym (-ₕDistᵣ 2 12 D₁ v))
          ∙ IsGroupHom.presinv (snd (map f)) (D₁ ⌣ v)
          ∙ sym (GroupTheory.invUniqueR K {g = fst (map f) (D₁ ⌣ v)} {h = fst (map f) (D₁ ⌣ v)} (kill (fst (map f) (D₁ ⌣ v))))

      coordinate : Coordinates 14 (septic ∘ fst encode) (EM∙ A 14)
      coordinate = transport-coordinates encode 14 septic (EM∙ A 14)
        (Step.raise A 1 10 sextic septic (Shift.On.shift 2 10 A (cup 2 12))
          (Shift.On.shifts 2 10 A (cup 2 12)) (λ f w x → With.At.add A 13 f _ _) twelve)
        where
        twelve : Coordinates 12 sextic (EM∙ A 12)
        twelve = subst (λ u → Coordinates 12 u (EM∙ A 12))
          (funExt λ y → cong sextic (secEq encode y))
          (transport-coordinates (invEquiv encode) 12 (sextic ∘ fst encode) (EM∙ A 12) (R.On.U₁₂ A))

    source : (coHomK-ptd 14 →∙ EM∙ A 14) ≃ B.source 14
    source = compEquiv (Shift.On.shift 2 10 A g , Shift.On.shifts 2 10 A g)
      (compEquiv (realize 12 L.cubic (S₊∙ 2 →∙ EM∙ A 14 ∙) ,
        subst (Coordinates 12 L.cubic) (sym (With.sphere A 2 12)) (R.On.V₁₂ A))
        (ST.map F.forget , F.mixed (FiveVanish.On.degree A 3)))
      where g = cup 2 12

    square : (f : coHomK-ptd 14 →∙ EM∙ A 14) →
      B.column 14 (fst source f) ≡ realize 14 (septic ∘ fst encode) (EM∙ A 14) f
    square f = cong ST.∣_∣₂ (Mixed.On.Product.mixed A 11 f (fst h) L.cubic) ∙ coefficient f

  abstract
    fourteen : isEquiv (B.column 14)
    fourteen = rCancelIsEquiv (B.column 14) (fst source)
      (subst isEquiv (sym (funExt square)) coordinate) (snd source)

    below : B.Below 15
    below = (Earlier.On.below h p A two , fourteen) , B.odd 7
