{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFreeLoop where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import AdamsTerms using (module At)
open import SuspendedProjectiveClass using (K)
open ST using (∣_∣₂)
open IsGroupHom

open import StableTower using (T₁₂)
open import StableProfiles using (P2)
open import ProbeFreeDomain using (B; s)
import FreeSteenrodLayer
import StableTimeline
import LoopFamilyReadout
import TwentyRelativeDomain
import ProbeFreeEntry as E
import ProbeFreeFourth
import ProbePartialFibre as P
import ProbeFreeSpecialize
import PrescribedProbeTracks

module Over (t : T₁₂) where
  open StableTimeline.Over t using (module B₂; t₃; module R₃′; X₃; o₃)
  module C = TwentyRelativeDomain.On false X₃ o₃
  private module A = P.At C.adjusted using (module Over; evaluate)
  module W = ProbeFreeSpecialize.Over B₂.S.q using (j; specializes)
  open W public using (j; specializes)

  β : B →∙ C.B
  fst β u = fst j u , fst s u
  snd β i = snd j i , snd s i

  f : B →∙ P.Y
  f = A.evaluate ∘∙ β
  F = A.Over.F B β
  p : F →∙ B
  p = fst , refl
  q : B →∙ K 55
  q = (fst , refl) ∘∙ f

  private
    module Layer = FreeSteenrodLayer.Layer P2 43 using (fundamental; reads)
    module R = LoopFamilyReadout.At.On B E.entry B₂.S.q Layer.fundamental Layer.reads using (reads)
    abstract
      r₀ : ∣ C.adjusted (0 , tt) ∘∙ β ∣₂ ≡ 0ₕ∙ 46
      r₀ = cong ∣_∣₂ (→∙Homogeneous≡ {g∙ = o₃ (0 , tt) ∘∙ j} (isHomogeneousEM {G = ℤ/2} 46) refl)
        ∙ R.reads (0 , tt) ∣ o₃ (0 , tt) ∣₂ (R₃′.incidence (snd t₃) (0 , tt)) ∙ E.row₀
      r₁ : ∣ C.adjusted (1 , tt) ∘∙ β ∣₂ ≡ 0ₕ∙ 49
      r₁ = cong ∣_∣₂ (→∙Homogeneous≡ {g∙ = o₃ (1 , tt) ∘∙ j} (isHomogeneousEM {G = ℤ/2} 49) refl)
        ∙ R.reads (1 , tt) ∣ o₃ (1 , tt) ∣₂ (R₃′.incidence (snd t₃) (1 , tt)) ∙ E.row₁
      r₂ : ∣ C.adjusted (2 , tt) ∘∙ β ∣₂ ≡ 0ₕ∙ 53
      r₂ = cong ∣_∣₂ (→∙Homogeneous≡ {g∙ = o₃ (2 , tt) ∘∙ j} (isHomogeneousEM {G = ℤ/2} 53) refl)
        ∙ R.reads (2 , tt) ∣ o₃ (2 , tt) ∣₂ (R₃′.incidence (snd t₃) (2 , tt)) ∙ E.row₂
      r₃ : ∣ C.adjusted (3 , tt) ∘∙ β ∣₂ ≡ 0ₕ∙ 54
      r₃ = cong ∣_∣₂ (→∙Homogeneous≡ {g∙ = o₃ (3 , tt) ∘∙ j} (isHomogeneousEM {G = ℤ/2} 54) refl)
        ∙ R.reads (3 , tt) ∣ o₃ (3 , tt) ∣₂ (R₃′.incidence (snd t₃) (3 , tt)) ∙ E.row₃
      r₄ : ∣ q ∣₂ ≡ E.row 4
      r₄ = cong ∣_∣₂ (→∙Homogeneous≡ {g∙ = o₃ (4 , tt) ∘∙ j} (isHomogeneousEM {G = ℤ/2} 55) refl)
        ∙ R.reads (4 , tt) ∣ o₃ (4 , tt) ∣₂ (R₃′.incidence (snd t₃) (4 , tt))
  open ProbeFreeFourth.At-map q r₄ public using (on-z; on-v)

  abstract
    fourth : ∣ q ∣₂ ≡ E.row 4
    fourth = r₄

    exists : T.∥ Σ[ g ∈ (F →∙ C.next) ] C.projection ∘∙ g ≡ β ∘∙ p ∥₁
    exists = A.Over.Given.assemble B β r₀ r₁ r₂ r₃

  -- Only these three choices are needed alongside the marked second
  -- observation. They are made on B before the fibre is formed.
  module Traces = PrescribedProbeTracks.Over.At C.adjusted B β using (Null)
  Low = Traces.Null (0 , tt) × Traces.Null (1 , tt) × Traces.Null (3 , tt)
  abstract
    low : T.∥ Low ∥₁
    low = T.map2 _,_ (T.map (cong fst) (Iso.fun ST.PathIdTrunc₀Iso r₀))
      (T.map2 _,_ (T.map (cong fst) (Iso.fun ST.PathIdTrunc₀Iso r₁))
        (T.map (cong fst) (Iso.fun ST.PathIdTrunc₀Iso r₃)))
