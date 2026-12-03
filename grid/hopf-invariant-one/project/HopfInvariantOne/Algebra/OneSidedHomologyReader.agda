{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.OneSidedHomologyReader where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Comparison.LocalHomotopyComparison as Local

-- In applications the three terms of S and T are groups of
-- operation-annihilating forms. Consequently the primitive below is a
-- member of that group, even before it is sent to the quotient.
module At {S T : H.ShortComplex ℓ-zero} (b : H.ChainMap S T) where
  private
    module R = H.ShortComplex S
    module B = H.ShortComplex T
    module F = H.Induced b
    module M = AbGroupStr (R.Middle .snd)
    module I = AbGroupStr (R.Incoming .snd)
    module Z = H.Construction S
    module W = H.Construction T
    module Map = H.ChainMap b

  module With (low : AbGroupHom B.Incoming R.Incoming)
    (mid : AbGroupHom B.Middle R.Middle)
    (commutes : (β : B.Incoming .fst) →
      R.incoming .fst (low .fst β) ≡ mid .fst (B.incoming .fst β))
    (two : (x : R.Middle .fst) → x M.+ x ≡ M.0g)
    (homotopy : Local.Law.Contraction S (λ x → mid .fst (Map.onMiddle .fst x))) where

    private module K = Local.Law.Contraction homotopy

    witness : B.Incoming .fst → R.Middle .fst → R.Incoming .fst
    witness β α = low .fst β I.+ K.back .fst α

    abstract
      boundary : (z : Z.Cycles .fst) (β : B.Incoming .fst) →
        B.incoming .fst β ≡ Map.onMiddle .fst (z .fst) →
        R.incoming .fst (witness β (z .fst)) ≡ z .fst
      boundary (α , closed) β reads =
        IsGroupHom.pres· (R.incoming .snd) (low .fst β) (K.back .fst α)
        ∙ cong₂ M._+_ (commutes β ∙ cong (mid .fst) reads)
          (sym (M.+IdR _) ∙ cong (M._+_ _)
            (sym (cong (K.next .fst) closed ∙ IsGroupHom.pres1 (K.next .snd))) ∙ K.square α)
        ∙ M.+Assoc v v α ∙ cong (M._+ α) (two v) ∙ M.+IdL α
        where
        v : R.Middle .fst
        v = mid .fst (Map.onMiddle .fst α)

      injective : isInjective F.onHomologyHom
      injective = SQ.elimProp (λ _ → isPropΠ (λ _ → Z.Hg.is-set _ _)) on-cycle
        where
        on-cycle : (z : Z.Cycles .fst) →
          W.class (F.onCycles z) ≡ W.Hg.0g → Z.class z ≡ Z.Hg.0g
        on-cycle z eq = Z.image→class-zero z (PT.map
          (λ { (β , p) → witness β (z .fst) , Z.cycle≡ (boundary z β (cong fst p)) })
          (W.class-zero→image (F.onCycles z) eq))
