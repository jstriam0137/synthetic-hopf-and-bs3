{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenMarked where

-- A specified Toda representative and the unique nonzero class of
-- filtration seven. Both axis equations are retained after transport.

open import Cubical.Foundations.Prelude
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T

private module EtaStarEarly where
  -- Separate the product of η* with η from κν by testing them before stabilization.

  open import Cubical.Data.Sigma using (_×_)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; 1π')
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import StableTower using (T₁₂; exists₁₂)
  open import EtaStarStable using (X; InBracket; by-eta)
  open import KappaNuSphere using (κν)
  open import EtaStarChoice public using (η*; member)
  import EtaStarDetectionAll
  import KappaNuStable
  import SixteenSurvival
  import SixteenEstimate
  import StableTimeline
  open ST using (∣_∣₂)

  module Over (t : T₁₂) where
    open StableTimeline.Over t using (X₂)
    open SixteenEstimate.Over t using (f₂)
    open SixteenSurvival.Over t using (module N; first)
    open EtaStarDetectionAll.Over t using (detect)

    abstract
      hit : T.∥ Σ[ v ∈ π' 62 X₂ ] (¬ isInKer N.r v) × (fst f₂ v ≡ η*) ∥₁
      hit = T.map (λ { (v , nz , e) → ∣ v ∣₂ , nz , e }) (detect η* member)

      live : (x : fst X) → InBracket x → ¬ (x ≡ 1π' 62)
      live x m z = T.rec Empty.isProp⊥ (λ { (u , nz , e) → first ∣ u ∣₂ nz (e ∙ z) }) (detect x m)

      eta : (x : fst X) → InBracket x → ¬ isInKer by-eta x
      eta x m z = T.rec Empty.isProp⊥ (λ { (u , nz , e) →
        fst (KappaNuStable.Over.distinct t u nz) (cong (fst by-eta) e ∙ z) }) (detect x m)

      distinct : (x : fst X) → InBracket x → ¬ (fst by-eta x ≡ κν)
      distinct x m z = T.rec Empty.isProp⊥ (λ { (u , nz , e) →
        snd (KappaNuStable.Over.distinct t u nz) (cong (fst by-eta) e ∙ z) }) (detect x m)

  hit = Over.hit

  abstract
    nonzero : ¬ (η* ≡ 1π' 62)
    nonzero e = T.rec Empty.isProp⊥ (λ t → Over.live t η* member e) exists₁₂

    product : ¬ isInKer by-eta η*
    product e = T.rec Empty.isProp⊥ (λ t → Over.eta t η* member e) exists₁₂

    distinct : ¬ (fst by-eta η* ≡ κν)
    distinct e = T.rec Empty.isProp⊥ (λ t → Over.distinct t η* member e) exists₁₂

open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom; compGroupHom; makeIsGroupHom)
open import StableStems.Range using (module Stem)
open import EighthClassification using (C₂; Klein)
open import StableTower using (exists₁₂)
open import SixteenCharts using (i; j)
open import SixteenBinary using (Mark; Late; Marked; bound)
open import SixteenIntegral using (separated)
open import CyclicDyadicPair using (Independent; module Pair)
open import EtaStarStable using (X)
open import EtaStarPeriod using (twice)
open EtaStarEarly public using (η*; member; product; distinct)
open import SixteenFiltrationLine public using (late) renaming (generator to filtration-seven)
import SixteenFiltrationLine as Line

import SixteenSurvival
import SpectrumCharts
import SpectrumPairings
import SixteenIntegral

abstract
  separate : ¬ (η* ≡ filtration-seven)
  separate q = T.rec Empty.isProp⊥ (λ t → T.rec2 Empty.isProp⊥
    (λ { (v , p , e) (w , _ , d) → SixteenSurvival.Over.separate t v p w (e ∙ q ∙ sym d) })
    (EtaStarEarly.hit t) (Line.on t filtration-seven late)) exists₁₂

  independent : Independent X 0 0 η* filtration-seven
  independent = twice η* member , SixteenIntegral.Sphere.twice 28 filtration-seven ,
    EtaStarEarly.nonzero , Line.nonzero , separate

private
  module Basis = Pair.With 0 0 0 0 refl refl X (π'-comm 60 {A = S₊∙ 46}) η* filtration-seven independent
    using (chart; first; second)
  small = bound separated

chart : GroupEquiv Klein X
chart = Basis.chart small

abstract
  first : fst (fst chart) i ≡ η*
  first = Basis.first

  second : fst (fst chart) j ≡ filtration-seven
  second = Basis.second

marked : Marked
marked = chart , subst Mark (sym first) (member , product , distinct) , subst Late (sym second) late

module Along {Y : Group₀} (e : GroupEquiv Y X) where
  equivalence : GroupEquiv Klein Y
  equivalence = compGroupEquiv chart (invGroupEquiv e)
  star = invEq (fst e) η*
  high = invEq (fst e) filtration-seven

  abstract
    star-mark : fst (fst equivalence) i ≡ star
    star-mark = cong (invEq (fst e)) first

    high-mark : fst (fst equivalence) j ≡ high
    high-mark = cong (invEq (fst e)) second

  coordinates = GroupEquiv→GroupHom (invGroupEquiv equivalence)
  first-coordinate second-coordinate : GroupHom Y C₂
  first-coordinate = compGroupHom coordinates (fst , makeIsGroupHom λ _ _ → refl)
  second-coordinate = compGroupHom coordinates (snd , makeIsGroupHom λ _ _ → refl)

  abstract
    reads-star : fst coordinates star ≡ i
    reads-star = cong (fst coordinates) (sym star-mark) ∙ retEq (fst equivalence) i

    reads-high : fst coordinates high ≡ j
    reads-high = cong (fst coordinates) (sym high-mark) ∙ retEq (fst equivalence) j

module Sphere (k : ℕ) = Along (SixteenIntegral.Sphere.compare k)
module Section (k : ℕ) = Along (SpectrumPairings.read 16 k 28)

stable : (k : ℕ) → GroupEquiv Klein (Stem.G 16 k)
stable = Sphere.equivalence

spectrum : (k : ℕ) → GroupEquiv Klein (SpectrumCharts.G 16 k)
spectrum = Section.equivalence
