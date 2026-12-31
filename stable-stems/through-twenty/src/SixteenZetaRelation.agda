{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenZetaRelation where

-- The Toda lift of a primitive binary generator dies by S⁹.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInIm)
open import LowProducts using (η)
open import SuspensionComposition using (iterate)
open import SuspendedClasses using (normalize)
open import ThreeByThree using (Period)
open import SixteenSixExact using (A₆; Y; H)
open import SixteenSixDouble using (E₆)
open import SixteenSixExponent using (A₇)
open import SevenEvenComposite using (E²; B; killed)
open import ZetaBracketParity using (c)
import SixteenSixDouble as D
import SixteenZetaLift as Z
import HigherStems.Toda as Toda
import TodaSuspension
import TodaNullFactor
import SixJames
import StemSeven.EtaPre as Pre
open IsGroupHom
open S using (∣_∣₂)

E³ = iterate 21 5 3

-- Precomposing by the fourfold suspension of η²σ reads the entire
-- suspended indeterminacy on S⁷.
t = suspMap 20 c
pre = Pre.With.At.by t (S₊∙ 7)
private
  module A = GroupStr (snd A₇)
  module X = GroupStr (snd B)
  module N = TodaNullFactor.At {E = S₊∙ 7} (η 9) t using (factor)
  module K (w : S₊∙ 11 →∙ S₊∙ 6) where
    module V = TodaSuspension.Between w (η 8) c using (member-at)
    abstract
      factor : (x : fst A₆) → Toda.Bracket.Member w (η 8) c x →
        isInIm pre (A.inv (fst E₆ x))
      factor x m = T.map (λ { (k , p) → ∣ k ∣₂ , cong ∣_∣₂
        (cong (k ∘∙_) (sym (normalize 21 t))) ∙ p }) (N.factor _
          (V.member-at (const∙ _ _) (η 9) t
            (cong ∣_∣₂ (normalize 10 w) ∙ D.Section.zero w)
            (cong ∣_∣₂ (normalize 11 (η 8))) (cong ∣_∣₂ (normalize 20 c)) x m))

abstract
  factor : (w : S₊∙ 11 →∙ S₊∙ 6) (x : fst A₆) → Toda.Bracket.Member w (η 8) c x →
    isInIm pre (GroupStr.inv (snd A₇) (fst E₆ x))
  factor = K.factor

  killed-pre : (k : fst (π'Gr 13 (S₊∙ 7))) → isInKer E² (fst pre k)
  killed-pre = S.elim (λ _ → S.isSetPathImplicit) λ k → killed k (suspMap 21 t)

private
  abstract
    vanishes : (w : S₊∙ 11 →∙ S₊∙ 6) (x : fst A₆) → Toda.Bracket.Member w (η 8) c x →
      isInKer E³ x
    vanishes w x m = sym (GroupTheory.invInv B (fst E³ x))
      ∙ cong X.inv (sym (presinv (snd E²) (fst E₆ x))
        ∙ T.rec (X.is-set _ _) (λ { (k , p) → cong (fst E²) (sym p) ∙ killed-pre k })
          (factor w x m)) ∙ GroupTheory.inv1g B

module On (h : SixJames.James) (p : SixJames.Agreement h) where
  abstract
    exists : T.∥ Σ[ x ∈ fst A₆ ] isInKer E³ x × (¬ Period 252 Y (fst (H h) x)) ∥₁
    exists = T.rec T.squash₁ (λ { (w , q) → T.map
      (λ { (x , m , d) → x , vanishes w x m , d }) (Z.With.lift-odd h w q) }) (D.On.exists h p)
