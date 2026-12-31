{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FundamentalClassifier where

-- The connected 1-truncation and its fundamental group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; invEq)
open import Cubical.Foundations.Equiv.Properties using (second-in-isEquiv-comp→isEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; compIso; isoToIsEquiv; isoToPath; isoFunInjective)
open import Cubical.Foundations.HLevels using (isOfHLevelPath)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM₁Iso; isConnectedEM₁; isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
import Cubical.HITs.EilenbergMacLane1 as B
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
import HopfInvariantOne.Serre.ConnectedEquivalence as Connected

module At (X : Pointed₀) (c : isConnected 2 (typ X)) where
  G = πGr 0 X
  private
    Y = Tr.∥ typ X ∥ 3
    ptY : Y
    ptY = Tr.∣ pt X ∣
    q : Iso (fst G) (ptY ≡ ptY)
    q = compIso Tr.setTruncTrunc2Iso (invIso (Tr.PathIdTruncIso 2))
    square : (g h : fst G) → Iso.fun q (GroupStr._·_ (snd G) g h) ≡ Iso.fun q g ∙ Iso.fun q h
    square = ST.elim2 (λ _ _ → isProp→isSet (Tr.isOfHLevelTrunc 3 ptY ptY _ _))
      (λ p r → cong-∙ (λ a → Tr.∣ a ∣) p r)
    read : B.EM₁ G → Y
    read = B.rec' G (Tr.isOfHLevelTrunc 3) ptY (Iso.fun q) square

    base : isEquiv (cong {x = B.embase} {y = B.embase} read)
    base = second-in-isEquiv-comp→isEquiv B.emloop (cong read) (Iso.fun q)
      (isoToIsEquiv (invIso (ΩEM₁Iso G))) (isoToIsEquiv q) refl

  classify : B.EM₁ G ≃ Y
  classify = read , Connected.Construction.is-equivalence B.embase (isConnectedEM₁ G)
    (subst isContr (isoToPath (Tr.truncOfTruncIso 2 1)) c) read base

  module Detect (V : AbGroup ℓ-zero) (vanish : isContr (coHomRed 1 V X)) where
    private
      H = AbGroup→Group V

      on-X : (u : typ X → EM V 1) → T.∥ u ≡ (λ _ → 0ₖ 1) ∥₁
      on-X u = Tr.rec {n = 1} T.squash₁ (λ p → T.map (cong fst)
        (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp vanish ST.∣ u , p ∣₂ (0ₕ∙ 1))))
        (fst (isConnectedPath 1 (isConnectedEM 1) (u (pt X)) (0ₖ 1)))

      on-B : (f : B.EM₁ G → EM V 1) → T.∥ f ≡ (λ _ → 0ₖ 1) ∥₁
      on-B f = T.map (λ p → funExt λ x → sym (cong f (Cubical.Foundations.Equiv.retEq classify x))
        ∙ extend (funExt⁻ p) (read x)) (on-X (λ x → f (invEq classify Tr.∣ x ∣)))
        where
        extend : ((x : typ X) → f (invEq classify Tr.∣ x ∣) ≡ 0ₖ 1) →
          (y : Y) → f (invEq classify y) ≡ 0ₖ 1
        extend = Tr.elim (λ _ → isOfHLevelPath 3 (hLevelEM V 1) _ _)

      loops : (f : B.EM₁ G → EM V 1) → (p : B.embase ≡ B.embase) → cong f p ≡ refl
      loops f p = T.rec (hLevelEM V 1 _ _ _ _)
        (λ q → subst (λ u → cong u p ≡ refl) (sym q) refl) (on-B f)

    trivial : (f : GroupHom G H) (x : fst G) → fst f x ≡ AbGroupStr.0g (snd V)
    trivial f x = isoFunInjective (invIso (ΩEM₁Iso H)) _ _
      (loops eval (B.emloop x) ∙ sym (B.emloop-1g H))
      where
      eval : B.EM₁ G → EM V 1
      eval = B.rec' G (hLevelEM V 1) (0ₖ 1) (λ g → B.emloop (fst f g))
        (λ g h → cong B.emloop (IsGroupHom.pres· (snd f) g h) ∙ B.emloop-comp H _ _)
