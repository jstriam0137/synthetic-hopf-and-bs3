{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreEtaCellDouble where

-- The two-cell complex Cη maps into the attached Moore space.
-- Twice the image of the geometric lift Vν is precisely the residual
-- shift. It is nonzero even after the extra Moore attachment.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (retEq)
import Cubical.Data.Sum.Base as Sum
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; cofiber-map∙)
open import SuspendedClasses using (S; up∙; pointed; normalize; compose-class)
open import SpectrumCharts using (from-base)
open import ConeMarked using (Cη₁₀; η₁₀)
open import EighthStem using (module Cone; i₊; four-Vν)
open import Epsilon using (ε; detect)
open import MooreEta using (include)
open import MooreDetector using (put; iε; iση; epsilon; sigma; test)
open import MooreLiftChoice using (split)
open import MooreEtaCell
open import NineGeometricKernel using (survives)
import ConeSuspension
open IsGroupHom

private
  module A = GroupStr (snd Target)
  module B = ConeSuspension.At η₁₀
  j = PointedArrow.quotient η₁₀
  to-Y = cofiber-map∙ (fst η₁₂) (fst attaching) (λ x → x) (fst i) (λ _ → refl)
  compare : S 2 Cη₁₀ →∙ Y
  compare = to-Y ∘∙ ≃∙map (B.equiv 2)

  normalized : {Z : Pointed₀} (f : S₊∙ 18 →∙ Z) →
    suspMap 18 (suspMap 17 f) ≡ up∙ 2 f
  normalized f = cong (suspMap 18) (sym (normalize 17 f)) ∙ sym (normalize 18 _)

send : GroupHom (π'Gr 17 Cη₁₀) Target
send = compGroupHom (suspMapπ'Hom 17)
  (compGroupHom (suspMapπ'Hom 18) (π'∘∙Hom 19 compare))

root = fst send Cone.Vν
shift = fst forget iε

abstract
  bottom : (x : fst (π'Gr 17 (S₊∙ 10))) → fst send (fst i₊ x) ≡ fst forget (fst put x)
  bottom = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    cong (fst (π'∘∙Hom 19 compare)) (cong ∣_∣₂ (normalized (j ∘∙ g)) ∙ compose-class 2 j g)
    ∙ pointed connected _ ((inc ∘∙ i) ∘∙ up∙ 2 g) (funExt λ z → cong (fst to-Y) (B.bottom 2 (fst (up∙ 2 g) z)))
    ∙ cong (fst (π'∘∙Hom 19 (inc ∘∙ i))) (cong ∣_∣₂ (sym (normalized g)))
    ∙ cong ∣_∣₂ (∘∙-assoc inc i (suspMap 18 (suspMap 17 g)))
    ∙ cong (λ z → fst forget (fst include
        (fst (suspMapπ'Hom 18) (fst (suspMapπ'Hom 17) z))))
        (sym (retEq (fst (from-base 8 1)) ∣ g ∣₂))

  live : ¬ (shift ≡ A.1g)
  live p = T.rec Empty.isProp⊥ (Sum.rec
    (λ h → survives (cong snd (sym epsilon ∙ cong (fst (fst split)) h ∙ pres1 (snd split))))
    (λ h → fzero≠fone (cong fst (sym epsilon ∙ cong (fst (fst split)) h ∙ sigma)))) (kernel iε p)

  twice : pos 2 ℤ[ Target ]· root ≡ shift
  twice = sym (homPresℤ· send Cone.Vν (pos 2)) ∙ cong (fst send) (sym detect) ∙ bottom ε

  four : pos 4 ℤ[ Target ]· root ≡ A.1g
  four = sym (homPresℤ· send Cone.Vν (pos 4)) ∙ cong (fst send) four-Vν ∙ pres1 (snd send)
