{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EtaStarAxis where

-- Lift both ⟨σ,2σ,η⟩ and ⟨σ,2σ,ν⟩. Any lift of a σ²
-- representative has nonzero double, which forces the Sq¹⁶ test.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import SteenrodChains using (Chain)
open import StableProfiles using (R2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import EtaStarRow
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective)
open import BinaryTowerLES using (V; module Op)
open import StableTower
open import StableAugmentation using (module Origin)
open import FiniteBinaryExtensions using (Two)
import AdamsDoubleReadout as Read
import StableTimeline
import StableHopfReadings
import FourteenDoubles
import LiftRepresentatives
import HopfReader
import EtaStarDetection
import EtaStarSquare
import EtaStarCone
import Toda
import TodaPostcomposition
open ST using (∣_∣₂)
open IsGroupHom

module Compute (t : T₁₂) (σ : S₊∙ 53 →∙ S₊∙ 46) (a : S₊∙ 60 →∙ S₊∙ 53)
  (m : ℕ) (bound : m < 15) (row : Chain)
  (h : S₊∙ (61 + m) →∙ S₊∙ 60) (first : HopfReader.At.Detects 46 8 53 σ)
  (second : HopfReader.At.Detects 53 8 60 a) (sq : EtaStarSquare.Test.Detects h)
  (two : Two (V 59 (StableTimeline.Over.X₀ t))) where
  open StableTimeline.Over t using (X₀; o₀; module B₀; module D₀; X₁; o₁; module B₁; X₂; h₁)

  module Bracket = Toda.Triple σ (a ∘∙ EtaStarCone.two) h using (InBracket; Right)
  module On (u : S₊∙ 53 →∙ X₁) = EtaStarDetection.Over m bound row o₁ u a h
    using (Boundary; Leading; realizes; Obstruction)
  down : (S₊∙ (62 + m) →∙ X₂) → S₊∙ (62 + m) →∙ X₀
  down v = B₀.S.projection ∘∙ (B₁.S.projection ∘∙ v)

  Detected : (X₂ →∙ EM∙ ℤ/2 (62 + m)) → Type
  Detected b = Σ[ v ∈ (S₊∙ (62 + m) →∙ X₂) ]
    Read.At.Reads (60 + m) v ∣ b ∣₂ × Bracket.InBracket ∣ down v ∣₂

  private
    module A = StableHopfReadings.Over.FirstSigma t σ
    module B = StableHopfReadings.Over.SecondSigma t a using (reads)
    module D = FourteenDoubles.Over t using (invisible₃; step₂)
    module H = Read.At 51 using (Reads)

    abstract
      bottom : A.A.Reads (idfun∙ X₀) ∣ o₀ (0 , tt) ∣₂
      bottom e = Origin.S.nonzero (sym (cong ∣_∣₂ (∘∙-idˡ Origin.S.gen)) ∙ e)

      double : Two (V 59 X₁)
      double x = D₀.vacant 59 tt _ (pres· (snd (B₀.proj 59)) x x ∙ two _)

    module Given (u : S₊∙ 53 →∙ X₁) (nz : H.Reads u ∣ o₁ (3 , tt) ∣₂) where
      module K = On u using (Boundary; Leading; Obstruction; realizes)
      module L = LiftRepresentatives.Along 59 B₁.S.projection (u ∘∙ a) using (realize)
      abstract
        fails : K.Obstruction
        fails x eq order = T.rec Empty.isProp⊥ (λ { ((v , e) , p) →
          T.rec Empty.isProp⊥ (λ { (w , live , d) →
            live (D.invisible₃ ∣ w ∣₂ (d ∙ cong (Op.twice (V 59 X₂)) p ∙ order)) })
            (D.step₂ v (B.reads second u nz v e)) }) (L.realize x eq)

        represent : B₀.S.projection ∘∙ u ≡ σ → K.Leading → T.∥ Bracket.Right ∥₁ →
          (b : X₂ →∙ EM∙ ℤ/2 (62 + m)) → K.Boundary b → T.∥ Detected b ∥₁
        represent e lead right b bd = T.map (λ { (v , read , l , r , p) → v , read ,
          subst (λ q → Bracket.InBracket ∣ B₀.S.projection ∘∙ q ∣₂) (sym p)
           (TodaPostcomposition.Along.post B₀.S.projection u σ e (a ∘∙ EtaStarCone.two) h l r) })
          (K.realizes lead right b bd (double ∣ u ∘∙ a ∣₂) fails sq)

  abstract
    represent : ((u : S₊∙ 53 →∙ X₁) → On.Leading u) → T.∥ Bracket.Right ∥₁ →
      (b : X₂ →∙ EM∙ ℤ/2 (62 + m)) → ((u : S₊∙ 53 →∙ X₁) → On.Boundary u b) →
      T.∥ Detected b ∥₁
    represent lead right b bd = T.rec T.squash₁ (λ { (u , nz , e) →
      Given.represent u nz (e ∙ ∘∙-idʳ σ) (lead u) right b (bd u) })
      (A.lifts first (idfun∙ X₀) bottom)

module Over (t : T₁₂) (σ : S₊∙ 53 →∙ S₊∙ 46) (a : S₊∙ 60 →∙ S₊∙ 53)
  (h : S₊∙ 61 →∙ S₊∙ 60) (first : HopfReader.At.Detects 46 8 53 σ)
  (second : HopfReader.At.Detects 53 8 60 a) (sq : EtaStarSquare.Test.Detects h)
  (two : Two (V 59 (StableTimeline.Over.X₀ t))) where
  open StableTimeline.Over t using (t₂; X₂; o₂; module B₂; module D₂; module R₂′)

  private
    index : B₂.E.Idx
    index = 8 , tt
    b = o₂ index
    module M = D₂.Single index tt using (onto)
    module R = Read.At 60 using (Hit)
    module K = Compute t σ a 0 (14 , refl) (R2 8) h first second sq two using (down; Detected; represent)

  open K public using (down)
  Detected = K.Detected b

  abstract
    represent : T.∥ Detected ∥₁
    represent = K.represent (λ u → EtaStarRow.On.leading u a h)
      (EtaStarCone.At.right σ a h) b (λ _ → R₂′.incidence (snd t₂) index)

    hit : R.Hit X₂ ∣ b ∣₂
    hit = T.map (λ { (v , nz , _) → v , nz }) represent

    mono : isInjective (B₂.proj 60)
    mono = T.rec (isPropIsInjective (B₂.proj 60))
      (λ { (v , nz) → D₂.injects 60 (M.onto ∣ v ∣₂ nz) }) hit
