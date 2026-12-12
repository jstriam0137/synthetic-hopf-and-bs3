{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.WallSections17 where

-- Ordinary section descent for finite families of opposed walls.  The
-- constant-input comparison is kept throughout the induction.  Compatible
-- clipped regions supply actual coefficient equivalences as explicit data.

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List using (List; []; _∷_; length)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Empty as Empty
open import Hopf.Cochains.SectionPullback
open import Hopf.Cochains.PullbackConstants
open import Hopf.Cochains.SuspensionDescent
open import Hopf.Geometry.WallSuspensionModel using
  (NormalizedChart; normalizedChart; chart; onConstants; WallSphere; emptyChart)
import Hopf.Geometry.GridWallRegions as Regions
import Hopf.Cochains.BoundedCochains as Cochains
import Hopf.Cochains.BoundedExcisionStages as Excision
import Hopf.Cochains.BoundedEmptySections as EmptySections
import Hopf.Cochains.RelativeExcision17 as Relative

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ) where

  module C = Cochains.Construction Cell proper inclusive weaken rank
  module W = Regions.Construction Cell inclusive
  open W

  module Target (X : Type ℓ) where

    Sec : Region → Type ℓ
    Sec b = C.Cochain17 (holds b) X

    -- Only the predicate is an implicit parameter.  Inferring an entire
    -- Region from its holds projection would leave prop/dec/down metas.
    restrict : {U V : Cell → Type ℓ} → ((p : Cell) → U p → V p)
      → C.Cochain17 V X → C.Cochain17 U X
    restrict j = C.res17 j

    clipped : {U V : Cell → Type ℓ} → ((p : Cell) → U p → V p)
      → (W : Region) → (p : Cell) → U p × holds W p → V p × holds W p
    clipped j W p x = j p (fst x) , snd x

    constant : (b : Region) → X → Sec b
    constant b = C.const17 (holds b)

    neither : {U L R O : Region} (d : CoverData U L R O)
      → (p : Cell) → (holds L p → Empty.⊥) → (holds R p → Empty.⊥)
      → holds U p → Empty.⊥
    neither d p nl nr u with covered d p u
    ... | inl l = nl l
    ... | inr r = nr r

    coverSquare : {U L R O : Region} (d : CoverData U L R O) (s : Sec U)
      → restrict (overlapLeft d) (restrict (leftIn d) s)
        ≡ restrict (overlapRight d) (restrict (rightIn d) s)
    coverSquare {U} d s i = restrict
      (λ p o → prop U p (leftIn d p (overlapLeft d p o))
        (rightIn d p (overlapRight d p o)) i) s

    abstract
      coverPullback : {U L R O : Region} (d : CoverData U L R O)
        → IsPullback {lb = restrict (overlapLeft d)} {rb = restrict (overlapRight d)}
          (restrict (leftIn d)) (restrict (rightIn d)) (coverSquare d)
      coverPullback {U} {L} {R} {O} d =
        Excision.Construction.Cover.Target.cochainPullback17
          Cell proper inclusive weaken reflexive rank
          (holds U) (holds L) (holds R) (holds O)
          (prop U) (prop L) (prop R) (prop O) (down L) (down R)
          (leftIn d) (rightIn d) (overlapLeft d) (overlapRight d)
          (overlapMember d) (neither d) (dec L) (dec R) X

      relativeCover : {U L R O V M N P : Region}
        (d : CoverData U L R O) (e : CoverData V M N P)
        (uv : Inclusion V U) (lm : Inclusion M L)
        (rn : Inclusion N R) (op : Inclusion P O)
        → isEquiv (restrict lm) → isEquiv (restrict rn) → isEquiv (restrict op)
        → isEquiv (restrict uv)
      relativeCover {U} {L} {R} {O} {V} {M} {N} {P} d e uv lm rn op =
        Relative.Construction.Diagram.Target.relative17
          Cell proper inclusive weaken rank
          (holds U) (holds L) (holds R) (holds O)
          (holds V) (holds M) (holds N) (holds P)
          (prop U) (prop L) (prop R) (prop V)
          (leftIn d) (rightIn d) (overlapLeft d) (overlapRight d)
          (leftIn e) (rightIn e) (overlapLeft e) (overlapRight e)
          uv lm rn op X (coverPullback d) (coverPullback e)

      emptyWalls : (b : Region) → isContr (Sec (walls [] b))
      emptyWalls b = EmptySections.Construction.EmptyRegion.empty17
        Cell proper inclusive weaken reflexive rank
        (holds (walls [] b)) (λ p u → Empty.rec* (snd u)) X

    data Comparisons : (fs : List FacetPair) (lo hi : Region)
      → Inclusion lo hi → Type (ℓ-suc ℓ) where
      compare-empty : {lo hi : Region} {j : Inclusion lo hi}
        → isEquiv (restrict j) → Comparisons [] lo hi j
      compare-step : {f : FacetPair} {fs : List FacetPair}
        {lo hi : Region} {j : Inclusion lo hi}
        → Comparisons fs lo hi j
        → Comparisons fs (clip lo (positive f)) (clip hi (positive f))
          (clipped j (positive f))
        → Comparisons fs (clip lo (negative f)) (clip hi (negative f))
          (clipped j (negative f))
        → Comparisons (f ∷ fs) lo hi j

    comparisonRoot : {fs : List FacetPair} {lo hi : Region} {j : Inclusion lo hi}
      → Comparisons fs lo hi j → isEquiv (restrict j)
    comparisonRoot (compare-empty e) = e
    comparisonRoot (compare-step unchanged pos neg) = comparisonRoot unchanged

    comparisonsFromClips : ∀ {ℓQ ℓT} (fs : List FacetPair)
      (Q : Region → Type ℓQ) (T : Region → Type ℓT)
      (test : (lo hi : Region) (j : Inclusion lo hi)
        → Q lo → T hi → isEquiv (restrict j))
      (lo hi : Region) (j : Inclusion lo hi)
      → AllClips Q fs lo → AllClips T fs hi → Comparisons fs lo hi j
    comparisonsFromClips [] Q T test lo hi j (clips-empty l) (clips-empty h) =
      compare-empty (test lo hi j l h)
    comparisonsFromClips (f ∷ fs) Q T test lo hi j
      (clips-step l lp ln) (clips-step h hp hn) = compare-step
        (comparisonsFromClips fs Q T test lo hi j l h)
        (comparisonsFromClips fs Q T test
          (clip lo (positive f)) (clip hi (positive f)) (clipped j (positive f)) lp hp)
        (comparisonsFromClips fs Q T test
          (clip lo (negative f)) (clip hi (negative f)) (clipped j (negative f)) ln hn)

    abstract
      wallComparison : (fs : List FacetPair) (lo hi : Region) (j : Inclusion lo hi)
        → Comparisons fs lo hi j
        → isEquiv (restrict (clipped j (wall-support fs)))
      wallComparison [] lo hi j c = isEquivFromIsContr
        (restrict (clipped j (wall-support []))) (emptyWalls hi) (emptyWalls lo)
      wallComparison (f ∷ fs) lo hi j (compare-step c cp cn) =
        relativeCover (negative-cover fs hi f) (negative-cover fs lo f)
          (clipped j (wall-support (f ∷ fs)))
          (clipped j (union (wall-support fs) (positive f)))
          (clipped j (negative f))
          (clipped (clipped j (negative f)) (wall-support fs))
          positiveComparison (comparisonRoot cn)
          (wallComparison fs (clip lo (negative f)) (clip hi (negative f))
            (clipped j (negative f)) cn)
        where
        positiveComparison : isEquiv
          (restrict (clipped j (union (wall-support fs) (positive f))))
        positiveComparison =
          relativeCover (positive-cover fs hi f) (positive-cover fs lo f)
            (clipped j (union (wall-support fs) (positive f)))
            (clipped j (wall-support fs)) (clipped j (positive f))
            (clipped (clipped j (positive f)) (wall-support fs))
            (wallComparison fs lo hi j c) (comparisonRoot cp)
            (wallComparison fs (clip lo (positive f)) (clip hi (positive f))
              (clipped j (positive f)) cp)

    module Coefficients (ambient : Region) (P : Type ℓ) (rho : P → Sec ambient) where

      CoefficientRoom : Region → Type ℓ
      CoefficientRoom b = Σ (Inclusion b ambient) (λ j → isEquiv (restrict j ∘ rho))

      coefficientAt : (b : Region) → CoefficientRoom b → (j : Inclusion b ambient)
        → isEquiv (restrict j ∘ rho)
      coefficientAt b (k , good) j = subst isEquiv
        (λ i p → restrict (inclusion-prop b ambient k j i) (rho p)) good

      coefficientComparison : (lo hi : Region) (j : Inclusion lo hi)
        → CoefficientRoom lo → CoefficientRoom hi → isEquiv (restrict j)
      coefficientComparison lo hi j low (k , high) =
        isEquiv[f∘equivFunA≃B]→isEquiv[f] (restrict j) (restrict k ∘ rho , high)
          (coefficientAt lo low (λ p u → k p (j p u)))

      comparisonsFromCoefficient : (fs : List FacetPair) (lo hi : Region)
        (j : Inclusion lo hi)
        → AllClips CoefficientRoom fs lo → AllClips CoefficientRoom fs hi
        → Comparisons fs lo hi j
      comparisonsFromCoefficient fs = comparisonsFromClips fs
        CoefficientRoom CoefficientRoom coefficientComparison

      wallReference : (fs : List FacetPair) (b : Region) (j : Inclusion b ambient)
        → P → Sec (walls fs b)
      wallReference fs b j p = restrict (λ q u → j q (fst u)) (rho p)

      wallModel : (fs : List FacetPair) (b : Region) (j : Inclusion b ambient)
        → AllClips CoefficientRoom fs b
        → NormalizedChart (WallSphere (length fs)) P (Sec (walls fs b)) (wallReference fs b j)
      wallModel [] b j h = emptyChart (wallReference [] b j) (emptyWalls b)
      wallModel (f ∷ fs) b j (clips-step hb hp hn) =
        normalizedChart D.suspensionModel D.suspensionConstant
        where
        bp = clip b (positive f)
        bn = clip b (negative f)
        cp = positive-cover fs b f
        cn = negative-cover fs b f
        jp : Inclusion bp b
        jp p u = fst u
        comparison = wallComparison fs bp b jp
          (comparisonsFromCoefficient fs bp b jp hp hb)

        rightRestriction : isEquiv (restrict (rightIn cp))
        rightRestriction = snd
          (compEquiv
            (pullbackMap {lb = restrict (overlapLeft cp)} {rb = restrict (overlapRight cp)}
              (restrict (leftIn cp)) (restrict (rightIn cp)) (coverSquare cp) , coverPullback cp)
            (compEquiv (isoToEquiv (pullbackSwapIso
              (restrict (overlapLeft cp)) (restrict (overlapRight cp))))
              (pullbackProjectionEquiv
                (restrict (overlapRight cp)) (restrict (overlapLeft cp)) comparison)))

        referencePositive : P → Sec (positive-step fs b f)
        referencePositive p = restrict (λ q u → j q (fst u)) (rho p)

        positiveGood : isEquiv referencePositive
        positiveGood = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          referencePositive (restrict (rightIn cp) , rightRestriction)
          (coefficientAt bp (all-clips-here hp) (λ p u → j p (fst u)))

        previous = wallModel fs bn (λ p u → j p (fst u)) hn
        module D = Descent
          (restrict (leftIn cn)) (restrict (rightIn cn))
          (restrict (overlapLeft cn)) (restrict (overlapRight cn))
          (coverSquare cn) (coverPullback cn) (wallReference (f ∷ fs) b j)
          positiveGood (coefficientAt bn (all-clips-here hn) (λ p u → j p (fst u)))
          (chart previous) (onConstants previous)
