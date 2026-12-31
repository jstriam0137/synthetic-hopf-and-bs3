{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NuStarChoice where

-- Slide the double to the first factor in ⟨σ,2σ,ν⟩.
-- The signed interchange of σ with itself fixes the left null.
-- Varying the null of σν now contributes only (2σ)·π₁₁.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import SuspensionComposition using (raise)
open import StablePrecomposition using (module StableRight)
open import HopfWitnesses using (σ; σ₄₆; σ₅₃; ν₆₀)
open import TowerEstimate using (Separated)
open import NuStarPrimary using (A; module P)
open import NuStarStable using (G₁₈; InBracket)
open import DoubledCone using (module LevelAt)
import EtaStarChoice
import SuspensionDoubling
import NuStarNull
import EighteenSigmaBound
import EighteenTail
import TodaFirstFactor
import TodaFixedImage
import TodaIndeterminacy
import HigherStems.Toda as Br
open ST using (∣_∣₂)
open IsGroupHom

two = LevelAt.two 51
g = σ₅₃ ∘∙ LevelAt.two 58
private module F = TodaFirstFactor.At σ₄₆ two σ₅₃ ν₆₀ using (module L; include)
private
  module J = TodaIndeterminacy.Spheres σ₄₆ g ν₆₀ using (agree)
  module R = GroupStr (snd G₁₈)
  module H = GroupStr (snd (π'Gr 63 (S₊∙ 53)))
  e = ∣ idfun∙ (S₊∙ 53) ∣₂

abstract
  slide : two ∘∙ σ₅₃ ≡ g
  slide = SuspensionDoubling.At.Along.action (S₊∙ 52) 58 (raise 14 7 44 σ)
    ∙ sym (LevelAt.double 58 σ₅₃)

  left : F.L.LeftNull
  left = ∘∙-assoc σ₄₆ two σ₅₃ ∙ cong (σ₄₆ ∘∙_) slide
    ∙ sym (∘∙-assoc σ₄₆ σ₅₃ (LevelAt.two 58)) ∙ EtaStarChoice.left

  right : T.∥ F.L.RightNull ∥₁
  right = Iso.fun ST.PathIdTrunc₀Iso NuStarNull.null

  larger : (v : fst G₁₈) → F.L.Member v → InBracket v
  larger v m = subst (λ u → u) (sym (J.agree v))
    (subst (λ z → Br.Bracket.Member σ₄₆ z ν₆₀ v) slide (F.include v m))

  double : (v : S₊∙ 64 →∙ S₊∙ 53) →
    ∣ (σ₄₆ ∘∙ two) ∘∙ v ∣₂ ≡ (∣ σ₄₆ ∘∙ v ∣₂ R.· ∣ σ₄₆ ∘∙ v ∣₂)
  double v = cong ∣_∣₂ (∘∙-assoc σ₄₆ two v)
    ∙ cong (fst (π'∘∙Hom 63 σ₄₆))
      (pres· (snd (StableRight.precompose 11 40 v (S₊∙ 53))) e e
        ∙ cong₂ H._·_ (cong ∣_∣₂ (∘∙-idʳ v)) (cong ∣_∣₂ (∘∙-idʳ v)))
    ∙ pres· (snd (π'∘∙Hom 63 σ₄₆)) ∣ v ∣₂ ∣ v ∣₂

module For {G : Group₀} (f : GroupHom G₁₈ G) (sep : Separated f) where
  private
    module M = TodaFixedImage.At (σ₄₆ ∘∙ two) σ₅₃ ν₆₀ using (module For)
    abstract
      kill : (v : S₊∙ 64 →∙ S₊∙ 53) → isInKer f ∣ (σ₄₆ ∘∙ two) ∘∙ v ∣₂
      kill v = cong (fst f) (double v) ∙ EighteenSigmaBound.For.sigma f sep ∣ v ∣₂
    module W = M.For f kill left right using (computes; image)

  ν* : fst G
  ν* = W.image

  abstract
    represents : T.∥ Σ[ x ∈ fst G₁₈ ] InBracket x × (fst f x ≡ ν*) ∥₁
    represents = T.map (λ q → F.L.value (left , q) ,
      larger _ T.∣ (left , q) , refl ∣₁ , sym (W.computes q)) right

open For P.binary EighteenTail.sep public using (ν*; represents)
