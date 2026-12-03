{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayWeightSlices where

-- Every associated graded group of the full May filtered polynomial
-- complex is equivalent to the actual subgroup on monomials of that
-- exact May weight. This supplies genuine independent basis slices,
-- not merely a spanning family or a filtered dimension bound.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using
  (_≤_; ≤-reflexive; ≤-suc; ≤-split; pred-≤-pred; <-irrefl; ≤0→≡0)
open import Cubical.Data.Bool.Base using (Bool; true; false; not; _and_)
open import Cubical.Data.Bool.Properties using (false≢true; ¬true→false)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Unit using (UnitAbGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.MayFiltration as Filtration
import HopfInvariantOne.Algebra.MayAssociatedGraded as Graded
import HopfInvariantOne.Algebra.PolynomialBandQuotient as Band
import HopfInvariantOne.Algebra.PolynomialCoefficients as Coefficients
import HopfInvariantOne.Algebra.SplitImageQuotient as Split

module Positive (p n : ℕ) where
  module F = Filtration.Construction n
  open F.W using (weight)
  open F.W.M using (Monomial)
  module Coefficient = Coefficients.Construction F.W.Variable F.W.variable-discrete

  contained : (m : Monomial) → F.within p m ≡ true → F.within (suc p) m ≡ true
  contained m chosen = F.within-complete (suc p) m (≤-suc (F.within-sound p m chosen))

  module B = Band.Construction F.W.Variable (F.within p) (F.within (suc p)) contained
  module Result = B.WithInclusion (Graded.lowerInclusion (suc p) n) (λ _ → refl)

  exact : Monomial → Bool
  exact = B.band

  private
    not-left-of-band : (a b : Bool) → not a and b ≡ true → a ≡ false
    not-left-of-band false b selected = refl
    not-left-of-band true b selected = Empty.rec (false≢true selected)

    not-below : (m : Monomial) → exact m ≡ true → weight m ≤ p → ⊥
    not-below m selected le = false≢true
      (sym (not-left-of-band (F.within p m) (F.within (suc p) m) selected)
        ∙ F.within-complete p m le)

  exact-sound : (m : Monomial) → exact m ≡ true → weight m ≡ suc p
  exact-sound m selected with ≤-split (F.within-sound (suc p) m (B.band-contained m selected))
  ... | inl strict = Empty.rec (not-below m selected (pred-≤-pred strict))
  ... | inr equal = equal

  exact-complete : (m : Monomial) → weight m ≡ suc p → exact m ≡ true
  exact-complete m equal = cong₂ _and_ (cong not omitted)
    (F.within-complete (suc p) m (≤-reflexive equal))
    where
    omitted : F.within p m ≡ false
    omitted = ¬true→false (F.within p m) (λ chosen → <-irrefl
      (subst (_≤ p) equal (F.within-sound p m chosen)))

  Slice : AbGroup ℓ-zero
  Slice = B.High.Group

  equivalence : AbGroupEquiv (Graded.Gr (suc p) n) Slice
  equivalence = Result.equivalence

  toSlice : AbGroupHom (Graded.Gr (suc p) n) Slice
  toSlice = Result.quotientProjectHom

  fromSlice : AbGroupHom Slice (Graded.Gr (suc p) n)
  fromSlice = Result.quotientSection

  to-from : (x : Slice .fst) → toSlice .fst (fromSlice .fst x) ≡ x
  to-from = Result.project-section

  from-to : (x : Graded.Gr (suc p) n .fst) → fromSlice .fst (toSlice .fst x) ≡ x
  from-to = Result.section-project

  on-monomial : (m : Monomial) (equal : weight m ≡ suc p)
    → toSlice .fst (Graded.monomialClass n (suc p) m (≤-reflexive equal)) .fst ≡ F.P.monomial-value m
  on-monomial m equal = F.S.select-included exact m (exact-complete m equal)

  monomial-class-nonzero : (m : Monomial) (equal : weight m ≡ suc p)
    → Graded.monomialClass n (suc p) m (≤-reflexive equal) ≡ Graded.Quotient.Qg.0g (suc p) n → ⊥
  monomial-class-nonzero m equal zero-class = Coefficient.monomial-nonzero m
    (sym (on-monomial m equal)
      ∙ cong (λ x → toSlice .fst x .fst) zero-class
      ∙ cong fst (IsGroupHom.pres1 (toSlice .snd)))

module Zero (n : ℕ) where
  module F = Filtration.Construction n
  module G = AbGroupStr (F.Filtered 0 .snd)

  module Result = Split.Construction UnitAbGroup (F.Filtered 0) (F.Filtered 0)
    (Graded.lowerInclusion 0 n) idGroupHom idGroupHom
    (λ _ → AbGroupStr.0g (UnitAbGroup .snd))
    (λ _ → refl) (λ _ → refl) (λ x → sym (G.+InvR x))

  equivalence : AbGroupEquiv (Graded.Gr 0 n) (F.Filtered 0)
  equivalence = Result.equivalence

  exact-sound : (m : F.W.M.Monomial) → F.within 0 m ≡ true → F.W.weight m ≡ 0
  exact-sound m chosen = ≤0→≡0 (F.within-sound 0 m chosen)
