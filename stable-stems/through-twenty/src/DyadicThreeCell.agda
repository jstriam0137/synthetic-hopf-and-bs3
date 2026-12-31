{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DyadicThreeCell where

-- For maps from a Moore space with one extra cell into ΩY, the
-- bottom restriction determines four times the entire class, as
-- soon as the mapping group of the top cell is killed by two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Exact using (im∈ker; ker∈im)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import SuspendedCofiber using (module Additivity)
open import DyadicPowers using (module Op; dyadic)
open import DoubledCone using (module LevelAt)
open import TodaDoublePeriod using (module Degree)
import StemSeven.EtaPre as Pre
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Loopspace using (Ω)
import Puppe
open IsGroupHom
open ST using (∣_∣₂)

module At (n k : ℕ) (c : S₊∙ (suc k) →∙ LevelAt.M.Cofiber n) (Y : Pointed₀) where
  private module A = LevelAt n using (module M; S; moore-period; two)
  module L = Puppe.Loops Y using (module Sequence; H)
  module M = L.Sequence A.two
  module C = L.Sequence c
  X = L.H C.C.Cofiber
  bottom = compGroupHom C.restrict M.restrict
  Top = L.H (S₊∙ (2 + k))

  private
    abstract
      suspended : (x : fst (L.H (S₊∙ (3 + n)))) →
        fst M.suspended x ≡ Op.twice (L.H (S₊∙ (3 + n))) x
      suspended = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        cong ∣_∣₂ (cong (g ∘∙_) (Pre.With.to-normal A.two))
        ∙ Degree.action n ∣ g ∣₂ ∙ sym (pres· (snd (Additivity.start (2 + n) Y)) ∣ g ∣₂ ∣ g ∣₂)

  abstract
    first : (x : fst (L.H A.M.Cofiber)) → isInKer M.restrict x →
      Op.twice (L.H A.M.Cofiber) x ≡ Op.1g (L.H A.M.Cofiber)
    first x z = T.rec (ST.squash₂ _ _) (λ { (v , e) →
      cong (Op.twice (L.H A.M.Cofiber)) (sym e) ∙ sym (pres· (snd M.collapse) v v)
      ∙ im∈ker (M.at-top _) T.∣ v , suspended v ∣₁ }) (ker∈im (M.at-cone x) z)

  module Given (period : (v : fst Top) → Op.twice Top v ≡ Op.1g Top) where
    abstract
      second : (x : fst X) → isInKer C.restrict x → Op.twice X x ≡ Op.1g X
      second x z = T.rec (ST.squash₂ _ _) (λ { (v , e) →
        cong (Op.twice X) (sym e) ∙ sym (pres· (snd C.collapse) v v)
        ∙ cong (fst C.collapse) (period v) ∙ pres1 (snd C.collapse) })
        (ker∈im (C.at-cone x) z)

    abstract
      four : (x : fst X) → isInKer bottom x → dyadic X 2 x ≡ Op.1g X
      four x z = second (Op.twice X x) (pres· (snd C.restrict) x x ∙ first _ z)

      eight : (x : fst X) → dyadic X 3 x ≡ Op.1g X
      eight x = four (Op.twice X x) (pres· (snd bottom) x x ∙ twice x)
        where
        twice : (x : fst X) → Op.twice (L.H A.S) (fst bottom x) ≡ Op.1g (L.H A.S)
        twice x = pres· (snd (Additivity.start (suc n) Y)) (fst bottom x) (fst bottom x)
          ∙ order (fst C.restrict x)
          where
          order : (v : fst (L.H A.M.Cofiber)) → Op.twice (π'Gr (suc n) (Ω Y)) (fst M.restrict v) ≡ Op.1g (L.H A.S)
          order = ST.elim (λ _ → ST.isSetPathImplicit) A.moore-period
