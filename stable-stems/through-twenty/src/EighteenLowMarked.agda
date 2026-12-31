{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenLowMarked where

-- The third and fourth binary charts in the eighteenth diagonal.
-- The fourth sphere splits off the fifteenth diagonal on S⁷.

private module EighteenThirdMarked where
  -- The two prescribed Moore halves and the compatible S³ and S⁵
  -- charts from the previous diagonal determine a definite embedding.

  import Cubical.HITs.PropositionalTruncation as T
  open import ReflectingJamesReadout using (james; comparison)

  private module EighteenThirdHalves where
    -- The two axes on S³ in the sixteenth diagonal lift through
    -- lower halves before right composition by the suspended class from π₁₈(S³) or by σ₁₂.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Fin using (fzero; fone)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.Homotopy.Group.Base using (π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
    open import ThirteenLow using (module Hopf)
    open import EpsilonSigma using (next)
    open import MooreHalfComposition using (module At)
    open import ThreeByThree using (send; Period)
    open import StableStems.SeventhRange using () renaming (projection to σ)
    open import UnstableClient using (six-three)
    open import SuspendedEtaChain using (η₃; four-three-square)
    open import RimProjection using (complete)
    open import JamesMuInput using (choice)
    open import JamesMuPoint using (m)
    open import MuClassification using (module Charts)
    open import FifteenFifthInclusion using (x)
    open import SixteenLowCharts using (module Axes)
    open import SeventeenJamesKernel using (basis)
    open import SplitKernel using (e₁; e₂)
    open import MooreHalfComparison using (module A; module B; module Target)
    import MooreHalfComparison as Lift
    import MooreJamesThird as Moore
    open ST using (∣_∣₂)

    private
      module X = GroupStr (snd A.G)
      abstract
        two-eta : Period 2 A.G ∣ η₃ ∣₂
        two-eta = cong (∣ η₃ ∣₂ X.·_) (X.·IdR ∣ η₃ ∣₂) ∙ four-three-square ∣ η₃ ∣₂

        two-mu : Period 2 B.G m
        two-mu = send {n = 2} (GroupEquiv→GroupHom (Charts.twelve-three choice)) (fzero , fone) refl

        exists : (n : ℕ) (v : fst (At.G james n)) → Period 2 (At.G james n) v → T.∥ At.Half james n v ∥₁
        exists n v t = T.rec T.squash₁ (λ p → Moore.On.Degree.exists james p n v t) comparison

        low : T.∥ A.Half ∣ η₃ ∣₂ ∥₁
        low = exists 3 ∣ η₃ ∣₂ two-eta

        from-short : (v : π' 18 (S₊∙ 3)) →
          Target.Half (fst (suspMapπ'Hom {A = S₊∙ 2} 17) (fst (fst (Hopf.chart 15)) v))
        from-short v = Lift.short (fst six-three) low v

        from-long : (v : fst B.G) → Period 2 B.G v → Target.Half (fst next v)
        from-long v two = Lift.long complete v (exists 11 v two) (σ 3)

        align : (v w : fst Target.G) → v ≡ w → Target.Half w → Target.Half v
        align v w e = subst Target.Half (sym e)

    abstract
      short : Target.Half (fst basis e₁)
      short = align (fst basis e₁) (fst (suspMapπ'Hom {A = S₊∙ 2} 17) (fst (fst (Hopf.chart 15)) x))
        Axes.first (from-short x)

      long : Target.Half (fst basis e₂)
      long = align (fst basis e₂) (fst next m) Axes.second (from-long m two-mu)

  open import Cubical.Foundations.Prelude hiding (lower)
  open import Cubical.Foundations.HLevels using (isSetΣSndProp)
  open import Cubical.Data.Sigma using (Σ≡Prop)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡; isSetGroupHom; isPropIsInjective)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import JamesTest using (Agreement)
  open import SeventeenLowMarked using (twenty-three; half; third)
  open import SeventeenFifthMarked using (twenty-two-five; plane)
  open EighteenThirdHalves using (short; long)
  open import EighteenThirdLift using (Lower; module On; module Bit)
  import EighteenThirdKernel as Kernel

  private
    module At (p : Agreement james) where
      module A = On james p twenty-three (half , third)
        (Kernel.On.With.mono james p twenty-three twenty-two-five plane)
      module V = A.Marked (fst long) (fst short) (fst (snd long)) (fst (snd short))
        (snd (snd long)) (snd (snd short))

    abstract
      same : (p q : Agreement james) → At.V.lower p ≡ At.V.lower q
      same p q = Σ≡Prop isPropIsInjective
        (GroupHom≡ (funExt λ _ → kerGroup≡ Bit.scale refl))

  lower : Lower
  lower = T.rec→Set (isSetΣSndProp isSetGroupHom isPropIsInjective) At.V.lower same comparison

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import KleinByKlein using (Model)
open import PlaneExtension using (exhaust)
open import EighteenThirdLift using (module Bit)
open EighteenThirdMarked using (lower)
open import EighteenFourthLine using (three-keys; Whole; module Four; module With)
open import EighteenLowerBounds using (five)
open import FifteenComplete using (twenty-two-seven)
import EighteenFourthKernel as K

third : GroupEquiv Model Bit.group
third = exhaust three-keys (K.three five 2) (fst lower) (snd lower)

fourth : GroupEquiv Whole Four.group
fourth = With.chart twenty-two-seven lower (K.upper five)
