{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinRadialIncidence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to real; inr to extra)
import Cubical.Data.FinData.Base as F
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙; isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Geometry.EMModTwoRigidity using (EM-mod2-equivalences-pointwise)
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
open import HopfInvariantOne.Geometry.ColoredJoinTotalAttachment using (module Extra)
import HopfInvariantOne.Geometry.ColoredJoinRadialCoefficients as Radial
import HopfInvariantOne.Geometry.ColoredJoinRadialConnecting as Last
import HopfInvariantOne.Geometry.ColoredJoinFacetConnecting as All
import HopfInvariantOne.Geometry.ColoredJoinCommonConnecting as Common

module At (U : Type₀) (s t : ℕ) (r : U → EM ℤ/2 t) where
  module Lower = Radial.Cohomology U ℤ/2 s t
  module Upper = Radial.Cohomology U ℤ/2 (suc s) t
  h : U → typ (Loops s (EM∙ ℤ/2 (s + t)))
  h = λ u → Lower.scalar .fst .fst (r u)
  module N = Last.At U s t ℤ/2 h
  remove = ≃∙map (Extra.remove Upper.R.e)
  private
    q = cong (Loops s) (EM≃ΩEM+1∙ {G = ℤ/2} (s + t))
    raise : Loops s (EM∙ ℤ/2 (s + t)) ≃∙ Loops (suc s) (EM∙ ℤ/2 (suc (s + t)))
    raise = pathToEquiv (cong typ q) , fromPathP (λ i → pt (q i))
    -- Both shifts are pointed equivalences out of K(F₂,t).
    values : N.shifted ≡ (λ u → Upper.scalar .fst .fst (r u))
    values = funExt λ u → EM-mod2-equivalences-pointwise t (compEquiv∙ Lower.scalar raise) Upper.scalar (r u)
    last-entry : All.At.entry U s t h F.zero ≡ N.entry
    last-entry = →∙Homogeneous≡ (isHomogeneousEM (s + t)) (funExt λ where
      (real (u , b)) → refl
      (extra tt) → refl)
    recorded : N.representative ≡ Upper.R.encode N.shifted ∘∙ remove
    recorded = →∙Homogeneous≡ (isHomogeneousEM (suc (s + t))) (funExt λ where
      (inl tt) → refl
      (inr (real z)) → refl
      (inr (extra tt)) → refl
      (push (real z) i) → refl
      (push (extra tt) i) → refl)
  abstract
    component : (i : F.Fin (suc (suc s))) → All.At.connected U s t h i ≡
      coHomFun∙ (suc (s + t)) remove (Upper.radial .fst ST.∣ r ∣₂)
    component i = All.same U s t h i F.zero ∙ cong (λ x → N.L.connecting .fst ST.∣ x ∣₂) last-entry ∙ N.normalizes
      ∙ cong ST.∣_∣₂ (recorded ∙ cong (λ α → Upper.R.encode α ∘∙ remove) values)

  module Shared (i : F.Fin (suc (suc s))) = Common.At U s (s + t) ℤ/2 h i using (value; computes)
  abstract
    radial : (i : F.Fin (suc (suc s))) → Shared.value i ≡
      coHomFun∙ (suc (s + t)) remove (Upper.radial .fst ST.∣ r ∣₂)
    radial i = Shared.computes i ∙ component i
