{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.LongRelativeCycleHom where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.LongIntervalSecondary as Long

module At (tower : TowerSix ℓ-zero) (n : ℕ) where
  private module L = Long.At tower n
  cycle : AbGroupHom (πAb (2 + n) (fiber∙ L.low)) L.P.SH.Cycles
  cycle .fst = L.Source.cycle
  cycle .snd = makeIsGroupHom λ x y → L.P.SH.cycle≡
    {x = L.Source.cycle (AbGroupStr._+_ (πAb (2 + n) (fiber∙ L.low) .snd) x y)}
    {y = L.P.SH.Zg._+_ (L.Source.cycle x) (L.Source.cycle y)} (IsGroupHom.pres· (L.shorten-low .snd) x y)
  class = compGroupHom cycle L.P.SH.classHom
