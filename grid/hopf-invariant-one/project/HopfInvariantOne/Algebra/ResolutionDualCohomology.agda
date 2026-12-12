{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ResolutionDualCohomology where

-- Applying actual linear Hom to an augmented module complex gives a
-- genuine cochain complex and kernel/image cohomology. Chain maps
-- induce contravariant maps, chain homotopies induce equal maps, and
-- the constructed split free-resolution comparison yields an actual
-- cohomology equivalence in every positive cohomological degree.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
open import Cubical.Algebra.AbGroup.Base
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Algebra.LinearHomGroup as LH
import HopfInvariantOne.Algebra.FreeResolutionComparison as RC
import HopfInvariantOne.Algebra.FreeResolutionHomotopy as RH
import HopfInvariantOne.Comparison.Homology as HC

module Construction (R : Ring ℓ-zero) (K M : LeftModule R ℓ-zero) (C : RC.AugmentedComplex R K) where
  private module C = RC.AugmentedComplex C

  Cochains : ℕ → AbGroup ℓ-zero
  Cochains n = LH.Hom R (C.object n) M

  differential : (n : ℕ) → AbGroupHom (Cochains n) (Cochains (suc n))
  differential n = LH.precompose R (C.object (suc n)) (C.object n) M (C.differential n)

  differential-squared : (n : ℕ) (f : Cochains n .fst)
    → differential (suc n) .fst (differential n .fst f) ≡ AbGroupStr.0g (Cochains (suc (suc n)) .snd)
  differential-squared n f = LH.Construction.hom-path R (C.object (suc (suc n))) M
    (funExt λ x → cong (f .fst) (C.differential-squared n x) ∙ IsLeftModuleHom.pres0 (f .snd))

  complex : (n : ℕ) → HC.ShortComplex ℓ-zero
  complex n .HC.ShortComplex.Incoming = Cochains n
  complex n .HC.ShortComplex.Middle = Cochains (suc n)
  complex n .HC.ShortComplex.Outgoing = Cochains (suc (suc n))
  complex n .HC.ShortComplex.incoming = differential n
  complex n .HC.ShortComplex.outgoing = differential (suc n)
  complex n .HC.ShortComplex.square-zero = differential-squared n

  module Homology (n : ℕ) = HC.Construction (complex n)

  Cohomology : ℕ → AbGroup ℓ-zero
  Cohomology n = Homology.Homology n

module Map (R : Ring ℓ-zero) (K M : LeftModule R ℓ-zero)
  {C D : RC.AugmentedComplex R K} (f : RC.ChainMap C D) where
  private
    module C = RC.AugmentedComplex C
    module D = RC.AugmentedComplex D
    module f = RC.ChainMap f
    module Source = Construction R K M D using (complex; Cohomology)
    module Target = Construction R K M C using (complex; Cohomology)

  chainMap : (n : ℕ) → HC.ChainMap (Source.complex n) (Target.complex n)
  chainMap n .HC.ChainMap.onIncoming = LH.precompose R (C.object n) (D.object n) M (f.map n)
  chainMap n .HC.ChainMap.onMiddle = LH.precompose R (C.object (suc n)) (D.object (suc n)) M (f.map (suc n))
  chainMap n .HC.ChainMap.onOutgoing = LH.precompose R (C.object (suc (suc n))) (D.object (suc (suc n))) M (f.map (suc (suc n)))
  chainMap n .HC.ChainMap.incoming-square a = LH.Construction.hom-path R (C.object (suc n)) M
    (funExt λ x → cong (a .fst) (f.differential-square n x))
  chainMap n .HC.ChainMap.outgoing-square a = LH.Construction.hom-path R (C.object (suc (suc n))) M
    (funExt λ x → cong (a .fst) (f.differential-square (suc n) x))

  module Induced (n : ℕ) = HC.Induced (chainMap n)

  onCohomology : (n : ℕ) → AbGroupHom (Source.Cohomology n) (Target.Cohomology n)
  onCohomology n = Induced.onHomologyHom n

module Functor (R : Ring ℓ-zero) (K M : LeftModule R ℓ-zero) where
  identity-action : (C : RC.AugmentedComplex R K) (n : ℕ) (x : Construction.Cohomology R K M C n .fst)
    → Map.onCohomology R K M (RH.identity C) n .fst x ≡ x
  identity-action C n = SQ.elimProp (λ _ → H.Hg.is-set _ _)
    (λ x → cong H.class (H.cycle≡ (LH.Construction.hom-path R (RC.AugmentedComplex.object C (suc n)) M refl)))
    where module H = Construction.Homology R K M C n using (module Hg; class; cycle≡)

  composition-action : {C D E : RC.AugmentedComplex R K} (f : RC.ChainMap C D) (g : RC.ChainMap D E)
    (n : ℕ) (x : Construction.Cohomology R K M E n .fst)
    → Map.onCohomology R K M (RH.compose f g) n .fst x
      ≡ Map.onCohomology R K M f n .fst (Map.onCohomology R K M g n .fst x)
  composition-action {C} f g n = SQ.elimProp (λ _ → H.Hg.is-set _ _)
    (λ x → cong H.class (H.cycle≡ (LH.Construction.hom-path R (RC.AugmentedComplex.object C (suc n)) M refl)))
    where module H = Construction.Homology R K M C n using (module Hg; class; cycle≡)

module HomotopyInvariance (R : Ring ℓ-zero) (K M : LeftModule R ℓ-zero)
  {C D : RC.AugmentedComplex R K} (f g : RC.ChainMap C D) (h : RH.Homotopy f g)
  (two-zero : RingStr._+_ (R .snd) (RingStr.1r (R .snd)) (RingStr.1r (R .snd))
    ≡ RingStr.0r (R .snd)) where
  private
    module C = RC.AugmentedComplex C
    module D = RC.AugmentedComplex D
    module f = RC.ChainMap f
    module g = RC.ChainMap g
    module h = RH.Homotopy h
    module Ms = LeftModuleStr (M .snd)
    module Char = RH.CharacteristicTwo R two-zero

    inverse-self : (x : M .fst) → Ms.- x ≡ x
    inverse-self x = sym (Ms.+IdL (Ms.- x))
      ∙ cong (Ms._+ (Ms.- x)) (sym (Char.double-zero M x))
      ∙ sym (Ms.+Assoc x x (Ms.- x))
      ∙ cong (Ms._+_ x) (Ms.+InvR x) ∙ Ms.+IdR x

  module At (n : ℕ) where
    private
      module Source = Construction.Homology R K M D n using (Cycles)
      module Target = Construction.Homology R K M C n using (boundaryHom; module Zg; cycle≡; module Hg)
      module F = Map.Induced R K M f n using (onCycles)
      module G = Map.Induced R K M g n using (onCycles)

      preimage : Source.Cycles .fst → LH.Hom R (C.object n) M .fst
      preimage x = compLeftModuleHom (h.homotopy n) (x .fst)

      closed-at : (x : Source.Cycles .fst) (y : D.object (suc (suc n)) .fst)
        → x .fst .fst (D.differential (suc n) .fst y) ≡ Ms.0m
      closed-at x y = cong (λ a → a .fst y) (x .snd)

      boundary-path : (x : Source.Cycles .fst)
        → Target.boundaryHom .fst (preimage x)
          ≡ Target.Zg._-_ (F.onCycles x) (G.onCycles x)
      boundary-path x = Target.cycle≡ (LH.Construction.hom-path R (C.object (suc n)) M (funExt pointwise))
        where
        pointwise : (a : C.object (suc n) .fst)
          → x .fst .fst (h.homotopy n .fst (C.differential n .fst a))
            ≡ Ms._+_ (x .fst .fst (f.map (suc n) .fst a)) (Ms.- x .fst .fst (g.map (suc n) .fst a))
        pointwise a = sym (Ms.+IdL _)
          ∙ cong (Ms._+ (x .fst .fst (h.homotopy n .fst (C.differential n .fst a))))
              (sym (closed-at x (h.homotopy (suc n) .fst a)))
          ∙ sym (IsLeftModuleHom.pres+ (x .fst .snd)
              (D.differential (suc n) .fst (h.homotopy (suc n) .fst a))
              (h.homotopy n .fst (C.differential n .fst a)))
          ∙ cong (x .fst .fst) (h.positive-square n a)
          ∙ IsLeftModuleHom.pres+ (x .fst .snd) (f.map (suc n) .fst a) (g.map (suc n) .fst a)
          ∙ cong (Ms._+_ (x .fst .fst (f.map (suc n) .fst a)))
              (sym (inverse-self (x .fst .fst (g.map (suc n) .fst a))))

    on-cohomology : (x : Construction.Cohomology R K M D n .fst)
      → Map.onCohomology R K M f n .fst x ≡ Map.onCohomology R K M g n .fst x
    on-cohomology = SQ.elimProp (λ _ → Target.Hg.is-set _ _)
      (λ x → SQ.eq/ (F.onCycles x) (G.onCycles x) PT.∣ preimage x , boundary-path x ∣₁)

module Comparison (R : Ring ℓ-zero) (K M : LeftModule R ℓ-zero) (I J : ℕ → Type₀)
  (S : RC.FreeComplex R K I) (T : RC.FreeComplex R K J)
  (splitS : RC.Splitting (RC.asComplex S)) (splitT : RC.Splitting (RC.asComplex T))
  (two-zero : RingStr._+_ (R .snd) (RingStr.1r (R .snd)) (RingStr.1r (R .snd))
    ≡ RingStr.0r (R .snd)) where
  private
    module Maps = RH.Comparison R K I J S T splitS splitT two-zero
    module Source = Construction R K M (RC.asComplex S) using (Cohomology)
    module Target = Construction R K M (RC.asComplex T) using (Cohomology)

  forward : (n : ℕ) → AbGroupHom (Source.Cohomology n) (Target.Cohomology n)
  forward n = Map.onCohomology R K M Maps.backward n

  backward : (n : ℕ) → AbGroupHom (Target.Cohomology n) (Source.Cohomology n)
  backward n = Map.onCohomology R K M Maps.forward n

  backward-forward : (n : ℕ) (x : Source.Cohomology n .fst) → backward n .fst (forward n .fst x) ≡ x
  backward-forward n x = sym (Functor.composition-action R K M Maps.forward Maps.backward n x)
    ∙ HomotopyInvariance.At.on-cohomology R K M (RH.compose Maps.forward Maps.backward)
        (RH.identity (RC.asComplex S)) Maps.left-homotopy two-zero n x
    ∙ Functor.identity-action R K M (RC.asComplex S) n x

  forward-backward : (n : ℕ) (x : Target.Cohomology n .fst) → forward n .fst (backward n .fst x) ≡ x
  forward-backward n x = sym (Functor.composition-action R K M Maps.backward Maps.forward n x)
    ∙ HomotopyInvariance.At.on-cohomology R K M (RH.compose Maps.backward Maps.forward)
        (RH.identity (RC.asComplex T)) Maps.right-homotopy two-zero n x
    ∙ Functor.identity-action R K M (RC.asComplex T) n x

  equivalence : (n : ℕ) → AbGroupEquiv (Source.Cohomology n) (Target.Cohomology n)
  equivalence n .fst = isoToEquiv (iso (forward n .fst) (backward n .fst) (forward-backward n) (backward-forward n))
  equivalence n .snd = forward n .snd
