{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.FiniteFiltrationLayerBound where

-- The forgetful map on relative cycles descends to the first boundary
-- homology. Its image contains every extendible class that vanishes on
-- the preceding stage. This is the subquotient step in the rank bound.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (isInIm; isInKer; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
import Cubical.HITs.SetQuotients as SQ
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Basic
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES

module Layer (G : AbGroup ℓ-zero) (n : ℕ) {W X Y Z : Pointed₀} (f : W →∙ X) (g : X →∙ Y) (h : Y →∙ Z) where
  d = suc n
  module F = Basic.Exact f G n
  module M = LES.Sequence g G n
  module N = LES.Sequence h G d
  incoming = compGroupHom F.quotient-pullback M.connecting
  outgoing = compGroupHom M.E⁺.quotient-pullback N.connecting
  complex : H.ShortComplex ℓ-zero
  H.ShortComplex.Incoming complex = coHomRedGr n G F.C.Cofiber
  H.ShortComplex.Middle complex = coHomRedGr d G M.C.Cofiber
  H.ShortComplex.Outgoing complex = coHomRedGr (suc d) G N.C.Cofiber
  H.ShortComplex.incoming complex = incoming
  H.ShortComplex.outgoing complex = outgoing
  H.ShortComplex.square-zero complex a = cong (N.connecting .fst) (M.quotient-connecting-zero (F.quotient-pullback .fst a))
    ∙ IsGroupHom.pres1 (N.connecting .snd)
  module C = H.Construction complex
  A = coHomRedGr d G Y
  private
    module V = AbGroupStr (A .snd)
    on-cycle : AbGroupHom C.Cycles A
    on-cycle .fst z = M.E⁺.quotient-pullback .fst (z .fst)
    on-cycle .snd = makeIsGroupHom λ x y → IsGroupHom.pres· (M.E⁺.quotient-pullback .snd) (x .fst) (y .fst)
    congruent : (x y : C.Cycles .fst) → C.Relation x y → on-cycle .fst x ≡ on-cycle .fst y
    congruent x y = PT.rec (V.is-set _ _) λ { (a , p) →
      sym (V.+IdR v) ∙ cong (v V.+_) (sym (V.+InvL w)) ∙ V.+Assoc v (V.- w) w
      ∙ cong (V._+ w) (sym (minus x y) ∙ cong (on-cycle .fst) (sym p) ∙ M.quotient-connecting-zero (F.quotient-pullback .fst a))
      ∙ V.+IdL w }
      where
      v = on-cycle .fst x
      w = on-cycle .fst y
      minus : (a b : C.Cycles .fst) → on-cycle .fst (a C.Zg.- b) ≡ on-cycle .fst a V.- on-cycle .fst b
      minus a b = IsGroupHom.pres· (on-cycle .snd) a (C.Zg.- b) ∙ cong (on-cycle .fst a V.+_) (IsGroupHom.presinv (on-cycle .snd) b)

  forget : AbGroupHom C.Homology A
  forget .fst = SQ.rec V.is-set (on-cycle .fst) congruent
  forget .snd = makeIsGroupHom (SQ.elimProp2 (λ _ _ → V.is-set _ _) (IsGroupHom.pres· (on-cycle .snd)))

  covers-filtration-piece : (y : A .fst) → isInKer M.E⁺.restriction y → isInIm N.E.restriction y → isInIm forget y
  covers-filtration-piece y previous extends = PT.map witness (M.E⁺.kernel-to-image y previous)
    where
    witness : (Σ[ x ∈ coHomRed d G M.C.Cofiber ] M.E⁺.quotient-pullback .fst x ≡ y) →
      Σ[ z ∈ C.Homology .fst ] forget .fst z ≡ y
    witness (x , e) = C.class (x , cong (N.connecting .fst) e ∙ N.image-restriction-kernel-connecting y extends) , e
