{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineWhiteheadCube where

-- The first suspension kernel at S⁹ in stem fourteen is represented
-- on S⁶ by an involution with Hopf image ν³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import LowProducts using (ν; ν·ν)
open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
open import StableStems.Third using (third-stem-at-one)
open import SuspensionComposition using (iterate; module Post)
open import ThreeByThree using (Period)
open import SplitKernel using (a₁)
open import FourteenthFiveDescent using (H; A)
open import FourteenthDescent using (module Nine)
open import MuProduct using (cube-axis; ν³)
open import NineClassification using (stable)
open import EleventhDescent using (B)
import MuClassification as M
import ElevenHighKernel as K
import SixJames
import SixthCubeInvolution as C
import SixNuLift
import NineNu
import NineKernel
open ST using (∣_∣₂)
open IsGroupHom

module D = NineKernel.James.Degree 7 21
wν² = fst D.attaching (fst (fst (sixth-stem 9)) (1 , tt))
E³ = iterate 19 5 3

private
  module L = NineKernel.James 7 using (module W)

  abstract
    nonzero : ¬ (ν³ ≡ 1π' 20)
    nonzero p = T.rec Empty.isProp⊥ (λ c → fzero≠fone {k = 0}
      (cong fst (sym (retEq (fst (stable c)) _)
        ∙ cong (invEq (fst (stable c))) (pres1 (snd (stable c)) ∙ sym p ∙ sym (cube-axis c))
        ∙ retEq (fst (stable c)) a₁))) M.exists

    pre : (z : fst B) →
      fst E³ (fst C.pre z) ≡ ST.map (_∘∙ ν 15) (fst C.rise z)
    pre = ST.elim (λ _ → ST.isSetPathImplicit) λ u → Post.natural 19 16 5 u 3 ∣ ν 12 ∣₂

    mark : (z : fst B) → fst C.rise z ≡ NineNu.wν → fst E³ (fst C.pre z) ≡ wν²
    mark z t = pre z ∙ cong (ST.map (_∘∙ ν 15))
      (t ∙ cong (fst K.N.attaching) (third-stem-at-one 12))
      ∙ cong ∣_∣₂ (∘∙-assoc L.W.w (ν 12) (ν 15))
      ∙ cong (fst D.attaching) (ν·ν 9 ∙ sym (sixth-stem-at-one 9))

abstract
  killed : isInKer Nine.E wν²
  killed = D.killed (fst (fst (sixth-stem 9)) (1 , tt))

  test : (h : SixJames.James) (p : SixJames.Agreement h) →
    T.∥ Σ[ x ∈ fst A ] Period 2 A x × ((fst E³ x ≡ wν²) × (¬ isInKer (H h) x)) ∥₁
  test h p = T.map (λ { (v , t , d) →
    fst C.pre v , C.On.twice h p v d , mark v t ,
      λ q → nonzero (sym (C.On.With.cube h p v t) ∙ q) }) SixNuLift.exists
