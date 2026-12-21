{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenFirstSuspension where

-- Every map S¹⁵ → S² factors through the complex Hopf fibration
-- and then through ν′. Its suspension therefore has a null factor
-- S⁷ → S³, even before any further suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isSetGroupHom)
open import SuspensionComposition using (iterate; raise; module Post)
open import HopfLiftDesuspension using (lift-over-sphere)
open import TwelfthThreeAxes using (axes)
open import StemSeven.EtaPre using (module With)
open import PrimaryFactor using (d)
import TwelfthBottom
import TwelfthBinary
import SeventhDetection as Low
import JamesFirstSuspension as First
open S using (∣_∣₂)

E = suspMapπ'Hom {A = S₊∙ 2} 14
via = compGroupHom (π'∘∙Hom 14 HopfMap) E

private
  after : π' 6 (S₊∙ 3) → GroupHom Low.B TwelfthBinary.D
  after = S.rec isSetGroupHom λ a → compGroupHom (iterate 11 2 3) (π'∘∙Hom 14 a)

  abstract
    on : (a : π' 6 (S₊∙ 3)) (v : fst Low.B) → isInKer via (fst (after a) v)
    on = S.elim2 (λ _ _ → S.isSetPathImplicit) λ a g →
      let h = HopfMap ∘∙ a
          r = raise 11 2 3 g
          pre = With.At.by r (S₊∙ 3)
      in cong (fst E) (cong ∣_∣₂ (sym (∘∙-assoc HopfMap a r)))
        ∙ Post.natural 14 5 1 h 1 ∣ r ∣₂
        ∙ cong (fst pre) (First.zero ∣ h ∣₂) ∙ IsGroupHom.pres1 (snd pre)

abstract
  hopf : (v : π' 15 (S₊∙ 3)) → isInKer via v
  hopf v = T.rec (S.squash₂ _ _) (λ { (w , t) → cong (fst via) (sym t) ∙ on d w })
    (TwelfthBottom.all v)

  zero : (x : π' 15 (S₊∙ 2)) → isInKer E x
  zero = S.elim (λ _ → S.isSetPathImplicit) λ u →
    let (a , t) = lift-over-sphere 12 u in cong (fst E) (sym (cong ∣_∣₂ t)) ∙ hopf ∣ a ∣₂
