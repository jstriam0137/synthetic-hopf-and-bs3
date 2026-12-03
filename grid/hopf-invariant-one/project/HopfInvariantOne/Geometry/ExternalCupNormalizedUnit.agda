{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ExternalCupNormalizedUnit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; isHomogeneousPi; →∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; zero; suc; isSetℕ; module PlusBis)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Algebra.Ring.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1∙; isHomogeneousEM)
import Cubical.Homotopy.Loopspace
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.ExternalCupBasisEntry as Positive
import HopfInvariantOne.Geometry.ExternalCupScalarColumn as Scalar
import HopfInvariantOne.Geometry.ExternalCupMappingChart as Chart
import HopfInvariantOne.Geometry.ExternalCupDiagonalGroups as D
import HopfInvariantOne.Geometry.IteratedCoefficientSquare as Q
import HopfInvariantOne.Geometry.FiniteExternalCupHomotopy as H
open PlusBis

module At (Y : Type₀) (R : Ring ℓ-zero) where
  G = Ring→AbGroup R
  A = EM∙ G
  unit = RingStr.1r (R .snd)
  module Ch = Chart.At Y R using (module M; up; chart; classes)
  module Sc = Scalar.At Y R using (column; stable)
  module Dg = D.At G using (diagonal)
  W = Ch.M.Mapping
  homogeneous : (d : ℕ) → isHomogeneous (W d)
  homogeneous d = isHomogeneousPi (λ _ → isHomogeneousEM d)
  Normal : (q : ℕ) → typ (W q) → Type₀
  Normal zero b = b ≡ λ _ → unit
  Normal (suc q) b = Unit
  raw : (p q : ℕ) → typ (W q) → A p →∙ W (p +' q)
  raw p q b .fst a y = Cup._⌣ₖ_ {G'' = R} {n = p} {m = q} a (b y)
  raw p q b .snd = funExt λ y → Cup.0ₖ-⌣ₖ {G'' = R} p q (b y)
  private
    module ForPositive (m : ℕ) (b : typ (W (suc m))) where
      module E = Positive.At Y R m b
      up-equal : E.E.up ≡ Ch.up (suc m)
      up-equal = funExt λ { zero → refl ; (suc p) → refl }
      evaluates : (p : ℕ) → Q.lift-map p (raw p (suc m) b) .fst (Q.raise A EM→ΩEM+1∙ p .fst unit)
        ≡ Ch.chart (suc m) p .fst b
      evaluates p = cong (λ c → Q.lift-map p c .fst (Q.raise A EM→ΩEM+1∙ p .fst unit))
        (→∙Homogeneous≡ (homogeneous (p +' suc m)) refl)
        ∙ E.evaluates p ∙ cong (λ up → Q.raise E.B up p .fst b) up-equal
    scalar : (p : ℕ) → A p →∙ W (p +' 0)
    scalar zero = Sc.column zero
    scalar (suc p) = Sc.column (suc p)
    stable : (p : ℕ) → Ch.up 0 p ∘∙ scalar p ≡ Cubical.Homotopy.Loopspace.Ω→ (scalar (suc p)) ∘∙ EM→ΩEM+1∙ p
    stable zero = Sc.stable zero
    stable (suc p) = Sc.stable (suc p)
    module Steps = Q.Diagram A (λ p → W (p +' 0)) (EM→ΩEM+1∙ {G = G}) (Ch.up 0) scalar stable
    scalar-unit : (p : ℕ) → raw p 0 (λ _ → unit) ≡ scalar p
    scalar-unit zero = →∙Homogeneous≡ (homogeneous 0) (funExt λ a → funExt λ _ → collapse 0 (+'-comm 0 0) a (Cup.⌣ₖ-1ₖ {G'' = R} 0 a))
      where
      collapse : (k : ℕ) (e : k ≡ k) (a : EM G k) {b : EM G k} → b ≡ subst (EM G) e a → b ≡ a
      collapse k e a v = v ∙ cong (λ p → subst (EM G) p a) (isSetℕ k k e refl) ∙ transportRefl a
    scalar-unit (suc p) = →∙Homogeneous≡ (homogeneous (suc p)) (funExt λ a → funExt λ _ → Cup.⌣ₖ-1ₖ {G'' = R} (suc p) a
      ∙ cong (λ e → subst (EM G) e a) (isSetℕ (suc p) (suc p) (+'-comm 0 (suc p)) refl) ∙ transportRefl a)
  evaluates : (p q : ℕ) (b : typ (W q)) → Normal q b →
    H.action p (raw p q b) (Dg.diagonal p .fst unit) ≡ Ch.classes q p .fst ST.∣ b ∣₂
  evaluates p zero b normalized = cong (λ c → H.action p c (Dg.diagonal p .fst unit))
    (cong (raw p 0) normalized ∙ scalar-unit p)
    ∙ cong ST.∣_∣₂ (cong (λ h → h .fst unit) (sym (Steps.iterated p)))
    ∙ cong (λ h → Ch.classes 0 p .fst ST.∣ h ∣₂) (sym normalized)
  evaluates p (suc q) b normal = cong ST.∣_∣₂ (ForPositive.evaluates q b p)
