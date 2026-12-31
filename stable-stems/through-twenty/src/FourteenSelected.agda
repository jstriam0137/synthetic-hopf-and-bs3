{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourteenSelected where

-- All charts on the fourteenth diagonal, with no free choice.
-- The Hopf invariant of κ₇ selects the missing binary direction.

open import Cubical.Foundations.Prelude

private module FourteenLowMarked where
  -- The corrected cubic class on S⁵ and the chosen half on S⁶ from
  -- stem eleven fix all the generator images in these two groups.
  open import Cubical.Foundations.HLevels using (isProp×)
  open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'-comm; π'Gr)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import StemSeven.TorsionTransfer using (inverse)
  import StemSeven.CoprimeSplit as CRT
  open import ChosenCharts using (C; _⊕_)
  open import PlaneExtension using (Line)
  open import FourteenOddDouble using (A₆)
  open import FourteenSixExtension using (Binary; axis; module At)
  open import FourteenSixBinaryBound using (module Four)
  import FourteenSixComplete
  import FourteenFifthBounds
  import FourteenFifthComplete as Five
  import CubicMarked
  import SixthChoice
  import SixthCubeInvolution as CubeLift
  import SixJames
  import MuClassification as Mu
  import TwoCyclicMarks

  module Ternary = Five.Mark CubicMarked.root using (chart; six-three)

  nineteen-five : GroupEquiv ((C 2 ⊕ C 2) ⊕ C 3) (π'Gr 18 (S₊∙ 5))
  nineteen-five = Ternary.chart

  -- Postcompose the fixed half with ν on the right. Every James
  -- comparison sends this same involution to the cube of ν.
  involution : fst A₆
  involution = fst CubeLift.pre (fst SixthChoice.choice)

  module Coordinates = TwoCyclicMarks.Pair 1 3

  Marked = Σ[ e ∈ GroupEquiv Line Binary ]
    (fst (fst (fst e) Coordinates.left) ≡ involution) × (fst (fst e) Coordinates.right ≡ axis)

  private
    module A = GroupStr (snd A₆)
    module B = GroupStr (snd Binary)

    abstract
      unique : isProp Marked
      unique (e , p , q) (d , r , s) = Σ≡Prop (λ _ → isProp× (A.is-set _ _) (B.is-set _ _))
        (Coordinates.unique e d (kerGroup≡ Four.scale (p ∙ sym r)) (q ∙ sym s))

    module With (h : SixJames.James) (p : SixJames.Agreement h) (c : Mu.Candidate) where
      private
        module J = CubeLift.On h p using (module With; twice)
        module W = At.With h p c involution
          (J.With.cube (fst SixthChoice.choice) (fst (snd SixthChoice.choice)))
          (J.twice (fst SixthChoice.choice) (snd (snd SixthChoice.choice))) using (module Cyclic)
        module D = W.Cyclic FourteenSixComplete.six using (chart; first-axis; second-axis)

      marked : Marked
      marked = D.chart , cong fst D.first-axis , D.second-axis

    module S = CRT.On A₆ (π'-comm 18 {A = S₊∙ 6})

  abstract
    marked : Marked
    marked = T.rec2 unique (λ { (h , p) c → With.marked h p c }) SixJames.extension Mu.exists

  binary : GroupEquiv Line Binary
  binary = fst marked

  twenty-six : GroupEquiv ((C 2 ⊕ C 4) ⊕ C 3) (π'Gr 19 (S₊∙ 6))
  twenty-six = compGroupEquiv (CRT.product binary Ternary.six-three)
    (compGroupEquiv (S.Split.equivalence 4 3 (inverse 4 3 3 2 refl))
      (S.full 12 FourteenFifthBounds.six))

private module FourteenChoice where
  -- The two axes on S⁹ stabilize to σ² and κ. This determines
  -- stabilization in all 64 cases and gives an explicit section.
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Data.Fin.Base using (fzero; fone; fzero≠fone)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import FourteenthDescent using (A₉; Stable; rise)
  open import FourteenthOctonion using (mark)
  open import FourteenOctonionKernel using (σ²₉)
  open import FourteenHopfChoice using (E²)
  open import FourteenFromNine public using (Choice; κ-bit; exists; from-nine)
  open import KappaSeven using (κ₇)
  import FourteenFromNine
  import SevenTernaryMark
  import FourteenStable as S
  import KappaStabilization as K
  import CyclicAxes

  Preimage : fst Stable → Type₀
  Preimage z = Σ[ v ∈ fst A₉ ] fst rise v ≡ z

  square-lift : Preimage S.σ²
  square-lift = σ²₉ , mark

  kappa-lift : Preimage S.κ
  kappa-lift = fst E² κ₇ , K.stabilizes

  private
    module Axes = CyclicAxes.With 0 0 S.chart using (module Lifts)
    module Representatives = Axes.Lifts rise σ²₉ (fst E² κ₇)
      (mark ∙ sym S.square) (K.stabilizes ∙ sym S.kappa) using (choose; section)

  -- A section on underlying sets. No additivity is asserted.
  section : (z : fst Stable) → Preimage z
  section z = Representatives.choose z , Representatives.section z

  abstract
    from-kappa : Preimage S.κ → Choice
    from-kappa (v , q) = v , λ p → fzero≠fone {k = 0}
      (sym p ∙ cong (λ z → snd (invEq (fst S.chart) z)) (q ∙ sym S.kappa)
        ∙ cong snd (retEq (fst S.chart) (fzero , fone)))

  module From (c : Choice) where
    private module A = FourteenFromNine.From c
    open A public using (twenty-three-nine; twenty-four-ten; twenty-five-eleven;
      twenty-six-twelve; twenty-seven-thirteen; marked-nine; marked-ten; second-nine)
    open A.Integral SevenTernaryMark.chart public using (twenty-one-seven; twenty-two-eight)

    private
      module Coordinates = CyclicAxes.With 14 2 twenty-three-nine using (module Map; i; j; left; right)
      module Display = Coordinates.Map rise using (evaluate)
      module R = GroupStr (snd Stable)

    abstract
      square-nine : fst rise Coordinates.left ≡ S.σ²
      square-nine = cong (fst rise) (snd marked-nine) ∙ mark

      kappa-nine : fst rise Coordinates.right ≡ S.κ
      kappa-nine = K.Marked.nine c

      stabilizes-nine : (x : fst A₉) → fst rise x ≡
        (pos (Coordinates.i x) ℤ[ Stable ]· S.σ²) R.· (pos (Coordinates.j x) ℤ[ Stable ]· S.κ)
      stabilizes-nine x = Display.evaluate x ∙ cong₂ R._·_
        (cong (pos (Coordinates.i x) ℤ[ Stable ]·_) square-nine)
        (cong (pos (Coordinates.j x) ℤ[ Stable ]·_) kappa-nine)

open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (G)
open import ChosenCharts using (C; _⊕_)
open import ThirteenLow public using (sixteen-two)
open import FourteenBottomCharts public using (seventeen-three; eighteen-four)
open FourteenLowMarked public using (nineteen-five; twenty-six)
open import FourteenUpperComplete public using (twenty-eight-fourteen; twenty-nine-fifteen)
open import KappaSeven public using (κ₇; bracket)
open import KappaStabilization public using (stabilizes; on-seven; coordinates; image) renaming (lift to lift-seven)
open FourteenChoice public using (section; square-lift; kappa-lift)
import FourteenStable as Stable
open Stable public using (module Sphere; module Section; κ; σ²)

abstract
  choice : FourteenChoice.Choice
  choice = FourteenChoice.from-kappa kappa-lift

private module D = FourteenChoice.From choice
open D public using (marked-nine; marked-ten; second-nine; square-nine; kappa-nine; stabilizes-nine)

twenty-one-seven : GroupEquiv ((C 8 ⊕ C 4) ⊕ C 3) (π'Gr 20 (S₊∙ 7))
twenty-one-seven = D.twenty-one-seven

twenty-two-eight : GroupEquiv (C 240 ⊕ (C 8 ⊕ C 4) ⊕ C 3) (π'Gr 21 (S₊∙ 8))
twenty-two-eight = D.twenty-two-eight

twenty-three-nine : GroupEquiv (C 16 ⊕ C 4) (π'Gr 22 (S₊∙ 9))
twenty-three-nine = D.twenty-three-nine

twenty-four-ten : GroupEquiv (C 16 ⊕ C 2) (π'Gr 23 (S₊∙ 10))
twenty-four-ten = D.twenty-four-ten

twenty-five-eleven : GroupEquiv (C 16 ⊕ C 2) (π'Gr 24 (S₊∙ 11))
twenty-five-eleven = D.twenty-five-eleven

twenty-six-twelve : GroupEquiv (C 12 ⊕ C 16 ⊕ C 2) (π'Gr 25 (S₊∙ 12))
twenty-six-twelve = D.twenty-six-twelve

twenty-seven-thirteen : GroupEquiv (C 16 ⊕ C 2) (π'Gr 26 (S₊∙ 13))
twenty-seven-thirteen = D.twenty-seven-thirteen

fourteenth-stem : (k : ℕ) → GroupEquiv (C 2 ⊕ C 2) (Stem.G 14 k)
fourteenth-stem k = Sphere.equivalence k

spectrum : (k : ℕ) → GroupEquiv (C 2 ⊕ C 2) (G 14 k)
spectrum k = Section.equivalence k
