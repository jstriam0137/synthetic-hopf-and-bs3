{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenMarked where

-- Marked basis in filtration order, transported to each stable
-- sphere and each truncation of the sphere spectrum.

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST

private module SeventeenEtaReading where
  -- Multiplication by η carries the distinguished filtration-seven
  -- class in stem 16 to a class detected in filtration eight.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Homotopy.Group.Base using (π')
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import TowerEstimate using (Tower; step; end)
  open import StableProfiles
  open import StableTower
  open import HopfWitnesses using (η₆₂; eta62)
  open import EtaStarStable using (Y; by-eta)
  import AdamsDoubleReadout as Read
  import StableTimeline
  import SixteenEstimate
  import SixteenFiltrationLine as Line
  import SeventeenEstimate
  import TowerProductProjection
  import HopfRow
  open ST using (∣_∣₂)

  product : fst Y
  product = fst by-eta Line.generator

  module Over (t : T₁₂) where
    open StableTimeline.Over t using
      (t₈; X₀; o₀; o₁; o₂; o₃; o₄; o₅; o₆; X₇; o₇; module C₇; X₈; o₈; module R₈′; h₁)
    open SeventeenEstimate.Over t using (f₇; f₈)
    a₈ = ∣ o₈ (2 , tt) ∣₂
    Marked = T.∥ Σ[ u ∈ (S₊∙ 63 →∙ X₈) ] Read.At.Reads 61 u a₈ × (fst f₈ ∣ u ∣₂ ≡ product) ∥₁

    private
      module A = SixteenEstimate.Over t using (f₇)
      module L = C₇.Axis (3 , tt) using (r)
      module Projection = TowerProductProjection.By 61 62 η₆₂ using (natural)
      prefix : Tower X₀
      prefix = step P0 45 o₀ (step P1 44 o₁ (step P2 43 o₂ (step P3 42 o₃
        (step P4 41 o₄ (step P5 40 o₅ (step P6 39 o₆ end))))))

      abstract
        point : (v : π' 62 X₇) → ¬ isInKer L.r v → fst A.f₇ v ≡ Line.generator → Marked
        point = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → T.squash₁))
          λ g live e → T.map
            (λ { (u , hit , p) → u , hit , cong (λ z → fst f₇ ∣ z ∣₂) p
              ∙ Projection.natural prefix ∣ g ∣₂ ∙ cong (fst by-eta) e })
            (HopfRow.Step.AtMap.Given.lifts P7 37 X₇ o₇ (3 , tt) 25 2 (R8 2)
              η₆₂ a₈ (0 , refl) refl tt refl (R₈′.incidence (snd t₈) (2 , tt)) eta62 g live)

    abstract
      marked : Marked
      marked = T.rec T.squash₁ (λ { (v , live , e) → point v live e })
        (Line.on t Line.generator Line.late)

open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom; compGroupHom; isPropIsInjective)
open import StableStems.Range using (module Stem)
open import StableTower using (T₁₂; exists₁₂)
open import BinaryFlagChart public using (Four; i; j; k; l)
open import BinaryFlagChart using (module Chart)
open import KappaNuSphere using (Y)
open import KappaNuSphere public using (κν)
open import SeventeenEarlyAxes public using (η*η)
open SeventeenEtaReading public using () renaming (product to filtration-eight)
open import SeventeenFiltrationLine public using (late) renaming (generator to filtration-nine)
open import SeventeenUpper using (bound)
open import SeventeenExponent using (twice)
import StableTimeline
import SeventeenTailInjection
import SeventeenEarlyAxes

import SeventeenFiltrationLine as Line
import SeventeenTailWitness
import SpectrumCharts
import SpectrumPairings

module Basis = Chart {Y} (π'-comm 61 {A = S₊∙ 46}) twice
  η*η κν filtration-eight filtration-nine using (chart; f; first; fourth; injects; second; third)

private
  module At (t : T₁₂) where
    open StableTimeline.Over t using (module B₄; module B₅; module B₆; module B₇; module B₈)
    open SeventeenTailInjection.Over t using (f₄)
    open SeventeenEarlyAxes.Over t using (early; middle; separate)
    open SeventeenTailWitness.Over t using (Eighth; Ninth; before; outside; inside; live)
    q = compGroupHom (B₅.proj 62) (B₄.proj 62)
    r = compGroupHom (B₈.proj 62) (compGroupHom (B₇.proj 62) (B₆.proj 62))

    abstract
      eighth : Eighth filtration-eight
      eighth = T.map (λ { (v , nz , e) → ST.∣ v ∣₂ , nz , e }) (SeventeenEtaReading.Over.marked t)

      ninth : Ninth filtration-nine
      ninth = Line.on t filtration-nine late

      independent : isInjective Basis.f
      independent = Basis.injects f₄ q r early middle separate
        (before _ eighth) (outside _ eighth) (inside _ ninth) (live _ ninth)

abstract
  independent : isInjective Basis.f
  independent = T.rec (isPropIsInjective Basis.f) At.independent exists₁₂

chart : GroupEquiv Four Y
chart = Basis.chart independent bound

abstract
  first : fst (fst chart) i ≡ η*η
  first = Basis.first

  second : fst (fst chart) j ≡ κν
  second = Basis.second

  third : fst (fst chart) k ≡ filtration-eight
  third = Basis.third

  fourth : fst (fst chart) l ≡ filtration-nine
  fourth = Basis.fourth

module Along {G : Group₀} (e : GroupEquiv G Y) where
  equivalence : GroupEquiv Four G
  equivalence = compGroupEquiv chart (invGroupEquiv e)

  coordinates : GroupHom G Four
  coordinates = GroupEquiv→GroupHom (invGroupEquiv equivalence)

  star = invEq (fst e) η*η
  middle = invEq (fst e) κν
  eighth = invEq (fst e) filtration-eight
  ninth = invEq (fst e) filtration-nine

  abstract
    star-mark : fst (fst equivalence) i ≡ star
    star-mark = cong (invEq (fst e)) first

    middle-mark : fst (fst equivalence) j ≡ middle
    middle-mark = cong (invEq (fst e)) second

    eighth-mark : fst (fst equivalence) k ≡ eighth
    eighth-mark = cong (invEq (fst e)) third

    ninth-mark : fst (fst equivalence) l ≡ ninth
    ninth-mark = cong (invEq (fst e)) fourth

    reads-star : fst coordinates star ≡ i
    reads-star = cong (fst coordinates) (sym star-mark) ∙ retEq (fst equivalence) i

    reads-middle : fst coordinates middle ≡ j
    reads-middle = cong (fst coordinates) (sym middle-mark) ∙ retEq (fst equivalence) j

    reads-eighth : fst coordinates eighth ≡ k
    reads-eighth = cong (fst coordinates) (sym eighth-mark) ∙ retEq (fst equivalence) k

    reads-ninth : fst coordinates ninth ≡ l
    reads-ninth = cong (fst coordinates) (sym ninth-mark) ∙ retEq (fst equivalence) l

module Sphere (d : ℕ) = Along
  (compGroupEquiv (invGroupEquiv (Stem.stabilize 17 d)) (Stem.stabilize 17 27))
module Section (d : ℕ) = Along (SpectrumPairings.read 17 d 27)

stable : (d : ℕ) → GroupEquiv Four (Stem.G 17 d)
stable = Sphere.equivalence

spectrum : (d : ℕ) → GroupEquiv Four (SpectrumCharts.G 17 d)
spectrum = Section.equivalence
