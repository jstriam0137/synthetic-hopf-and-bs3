{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ForwardMilnorReaderSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupHom≡; GroupEquiv→GroupHom; invGroupEquiv)
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Geometry.ActualFreeBarHomCobar as Cobar
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Comparison.Homology as H

module At (range : G.Cutoffs) (t s : ℕ) {X Y : H.ShortComplex ℓ-zero} (vertical : H.ChainMap X Y) where
  private
    module N = Cobar.In.Cohomology range t s using (target; homology-equivalence)
    module A = H.Construction X using (Cycles; Homology; class)
    module B = H.Construction Y using (Cycles; Homology; class)
    module Z = H.Construction N.target using (Cycles; class; cycle≡)
    module F = H.Induced vertical using (onCycles; onHomologyHom)
    T = BG.CohomologyPositive t s
    module M = AbGroupStr (T .snd)
    milnor = GroupEquiv→GroupHom (invGroupEquiv N.homology-equivalence)
  module From (read₀ : AbGroupHom A.Homology T) (read₁ : AbGroupHom B.Homology T)
    (left : A.Cycles .fst → Z.Cycles .fst) (right : B.Cycles .fst → Z.Cycles .fst)
    (compute₀ : (x : A.Cycles .fst) → read₀ .fst (A.class x) ≡ milnor .fst (Z.class (left x)))
    (compute₁ : (x : B.Cycles .fst) → read₁ .fst (B.class x) ≡ milnor .fst (Z.class (right x))) where
    abstract
      natural : ((x : A.Cycles .fst) → left x .fst ≡ right (F.onCycles x) .fst) →
        read₀ ≡ compGroupHom F.onHomologyHom read₁
      natural square = GroupHom≡ (funExt (SQ.elimProp (λ _ → M.is-set _ _)
        (λ x → compute₀ x ∙ cong (λ z → milnor .fst (Z.class z)) (Z.cycle≡ (square x)) ∙ sym (compute₁ (F.onCycles x)))))
