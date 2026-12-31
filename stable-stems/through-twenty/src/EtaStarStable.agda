{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EtaStarStable where

-- An integral Toda representative in stem sixteen which is seen
-- by right multiplication by η. No global choice of a tower is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import FiniteBinaryExtensions using (Two)

private module EtaStarProduct where
  -- An element of ⟨σ,2σ,η⟩ which stays nonzero after composition
  -- with η. The Sq² coordinate on the third layer cannot come from
  -- the kernel of projection, even though that kernel need not vanish.
  import Cubical.Data.Empty
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Homotopy.Group.Base using (π'; 1π')
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import BinaryTowerLES using (V)
  open import StableTower
  open import StableProfiles
  import StableTimeline
  import StableHopfReadings
  import SphericalBoundary
  import RestrictRow
  import HopfReader
  import EtaStarSquare
  import EtaStarCone
  import EtaStarAxis
  import Toda
  open ST using (∣_∣₂)

  module Over (t : T₁₂) (η : S₊∙ 63 →∙ S₊∙ 62) (sq : HopfReader.At.Detects 62 2 63 η) where
    open StableTimeline.Over t using
      (t₃; module B₀; module D₀; module B₁; module D₁; X₂; o₂; module B₂; X₃; o₃; module C₃;
       module R₃′; h₂)
    private
      module A = StableHopfReadings.Over.StarEta t η using (lifts; module A; module B)
      module R = C₃.Axis (7 , tt) using (r)
      p = B₀.S.projection
      q = B₁.S.projection

      abstract
        invisible : (x : π' 63 X₃) → isInKer (B₂.proj 62) x → isInKer R.r x
        invisible = SphericalBoundary.At.on-kernel 62 B₂.S.q ∣ o₃ (7 , tt) ∣₂ (R₃′.boundary (7 , tt))
          (R₃′.incidence (snd t₃) (7 , tt))
          (RestrictRow.AtLayer.on-sphere P2 42 20 (R3 7) tt)

        reflect : (x : π' 63 X₂) → isInKer (B₀.proj 62) (fst (B₁.proj 62) x) → x ≡ 1π' 63
        reflect x h = D₁.vacant 62 tt x (D₀.vacant 62 tt _ h)

    abstract
      nonzero : (u : S₊∙ 62 →∙ X₂) → A.A.Reads u ∣ o₂ (8 , tt) ∣₂ →
        ¬ (∣ (p ∘∙ (q ∘∙ u)) ∘∙ η ∣₂ ≡ 1π' 63)
      nonzero u nz h = T.rec Cubical.Data.Empty.isProp⊥ (λ { (v , live , e) →
        live (invisible ∣ v ∣₂ (cong ∣_∣₂ e ∙ reflect ∣ u ∘∙ η ∣₂
          (cong ∣_∣₂ (cong (p ∘∙_) (sym (∘∙-assoc q u η)) ∙ sym (∘∙-assoc p (q ∘∙ u) η)) ∙ h))) })
        (A.lifts sq u nz)

  module For (σ : S₊∙ 53 →∙ S₊∙ 46) (a : S₊∙ 60 →∙ S₊∙ 53) (h : S₊∙ 61 →∙ S₊∙ 60)
    (η : S₊∙ 63 →∙ S₊∙ 62) where
    module Bracket = Toda.Triple σ (a ∘∙ EtaStarCone.two) h using (InBracket)
    Witness = Σ[ u ∈ (S₊∙ 62 →∙ S₊∙ 46) ] Bracket.InBracket ∣ u ∣₂ ×
      (¬ (∣ u ∘∙ η ∣₂ ≡ 1π' 63))

    module From (first : HopfReader.At.Detects 46 8 53 σ)
      (second : HopfReader.At.Detects 53 8 60 a) (sq : EtaStarSquare.Test.Detects h)
      (test : HopfReader.At.Detects 62 2 63 η) (two : Two (V 59 (S₊∙ 46))) where
      private
        one : (t : T₁₂) → T.∥ Witness ∥₁
        one t = T.map (λ { (u , nz , m) → D.down u , m , Over.nonzero t η test u nz }) D.represent
          where module D = EtaStarAxis.Over t σ a h first second sq two using (down; represent)

      abstract
        survives : T.∥ Witness ∥₁
        survives = T.rec T.squash₁ one exists₁₂

open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer)
open import StableStems.Range using (module Stem)
open import HopfWitnesses using
  (σ₄₆; σ₅₃; η₆₀; η₆₁; η₆₂; sigma46; sigma53; suspended; eta62)
import StemSeven.EtaPre as Pre
import FourteenStable

open ST using (∣_∣₂)

S = S₊∙ 46
X = Stem.G 16 28
Y = Stem.G 17 27

private module W = EtaStarProduct.For σ₄₆ σ₅₃ η₆₀ η₆₂ using (module Bracket; Witness; module From)
open W.Bracket public using (InBracket)

by-eta : GroupHom X Y
by-eta = Pre.With.At.by η₆₁ S

private
  module A = GroupStr (snd (Stem.G 14 30))

  abstract
    two : Two (Stem.G 14 30)
    two x = cong (x A.·_) (sym (A.·IdR x)) ∙ FourteenStable.Sphere.twice 30 x

abstract
  representative : T.∥ W.Witness ∥₁
  representative = W.From.survives sigma46 sigma53 suspended eta62 two

  product : T.∥ Σ[ x ∈ fst X ] InBracket x × (¬ isInKer by-eta x) ∥₁
  product = T.map (λ { (v , c , h) → ∣ v ∣₂ , c , h }) representative
