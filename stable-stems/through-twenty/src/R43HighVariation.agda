{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43HighVariation where

open import Cubical.Data.Unit using (tt)

-- The calibration works for every comparison, up to a single
-- explicitly recorded primary term.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)

private module R43HighCalibration where
  -- The character on Z is fixed by restriction to the two-line test.
  -- Move the resulting track through the first square and then pull
  -- back by the Bockstein of the original letter.

  open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
  import Cubical.HITs.PropositionalTruncation as T

  private module R43HighDecomposition where
    -- A specified representative of each integral-input word of weight
    -- seven, with a square-zero comparison at the next degree.

    private module R43HighReadings where
      -- Dual functionals for the two low-dimensional integral columns.
      -- Pullback by the Bockstein appends Sq¹, giving four distinct
      -- admissible words, two in each degree.
      open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
      open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
      open import Cubical.Data.Bool using (Bool; false; true)
      open import Cubical.Data.List.Base using ([]; _∷_)
      open import Cubical.Data.Unit using (tt)
      open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
      open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
      open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
      open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
      open import AdamsTerms using (module At)
      open import SuspendedProjectiveClass using (K)
      open IsGroupHom

      import SphereReductionDomain
      module I = SphereReductionDomain.At 51
      open import SteenrodOnClasses using (first-word)
      open import ProbeComparisonEntries using (ι)
      open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
      open import SteenrodCoefficient using (module Window)
      import IntegralFirstSquare
      import SingleEMBasis

      private
        module F = At (K 51)
        module B = IntegralFirstSquare.Degree 49
        abstract
          reads : ∣ I.s ∘∙ B.β ∣₂ ≡ SqRed⁺ 51 1 (ι 51)
          reads = B.reads ∙ F.R.faithful 52 _ _
            (first-word {X = K 51} {n = 51} (ι 51) ∙ sym (F.R.square 51 1 (ι 51)))

      module Degree59 where
        module A = Window 50 8
        private
          module S = SingleEMBasis.Window 50 8 (42 , refl)
          abstract
            x : coHomFun∙ 59 B.β (SqRed⁺ 52 7 ∣ I.s ∣₂) ≡ (SqRed⁺ 52 7 (SqRed⁺ 51 1 (ι 51)))
            x = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)
              ∙ cong (λ z → (SqRed⁺ 52 7 z)) reads
            y : coHomFun∙ 59 B.β (SqRed⁺ 54 5 (SqRed⁺ 52 2 ∣ I.s ∣₂)) ≡ (SqRed⁺ 54 5 (SqRed⁺ 52 2 (SqRed⁺ 51 1 (ι 51))))
            y = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)
              ∙ cong (λ z → (SqRed⁺ 54 5 (SqRed⁺ 52 2 z))) reads
        module Read (weight : Word → Bool) where
          private
            c : Σ[ χ ∈ A.Test ] A.Acts χ weight
            c = A.extend S.extend weight
            module J = A.Read (fst c) weight (snd c)
          test = compGroupHom (coHomHom∙ 59 B.β) (fst c)
          abstract
            first : fst test (SqRed⁺ 52 7 ∣ I.s ∣₂) ≡ weight (7 ∷ 1 ∷ [])
            first = cong (fst (fst c)) (x ∙ sym (transportRefl (SqRed⁺ 52 7 (SqRed⁺ 51 1 (ι 51)))))
              ∙ J.project (7 ∷ 1 ∷ []) refl ∙ J.compute 2 (7 ∷ 1 ∷ []) tt ∙ SteenrodCoefficient.B.+IdR _
            second : fst test (SqRed⁺ 54 5 (SqRed⁺ 52 2 ∣ I.s ∣₂)) ≡ weight (5 ∷ 2 ∷ 1 ∷ [])
            second = cong (fst (fst c)) (y ∙ sym (transportRefl (SqRed⁺ 54 5 (SqRed⁺ 52 2 (SqRed⁺ 51 1 (ι 51))))))
              ∙ J.project (5 ∷ 2 ∷ 1 ∷ []) refl ∙ J.compute 2 (5 ∷ 2 ∷ 1 ∷ []) tt ∙ SteenrodCoefficient.B.+IdR _
        private
          l r : Word → Bool
          l (7 ∷ 1 ∷ []) = true
          l _ = false
          r (5 ∷ 2 ∷ 1 ∷ []) = true
          r _ = false
        module Left = Read l
        module Right = Read r

    open import Cubical.Data.Bool using (Bool; false)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ∙_)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
    open import PointwiseAdem using (E; add)
    open import EMTrackTest using (module At; module F)
    import FibreBinaryBoundary as FB
    open import AdamsTerms using (H)
    import R43FoldClasses as Classes
    open IsGroupHom
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; Sq⁺∙)
    open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-zero)
    open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ)
    open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺-additive)
    open import PointwiseAdemNormalForm using (adem)
    open import Cubical.Data.Bool using (true)
    open import Cubical.Data.Unit using (tt)
    open import R43HighSpan using (module I; s)
    open import BinarySubspace using (Subspace; has; prop; base) renaming (add to closed)
    open import R43ProjectiveTest using (test)
    import R43ProjectiveTest as P

    open R43HighReadings using (module Degree59)
    open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
    open import R43Fold using (scale)
    import AdamsTerms
    import BinarySectionPair

    open Degree59 using (module Left; module Right)
    private
      module A = Classes.On.In I.Z 58
      x = SqRed⁺ 52 7 s
      y = SqRed⁺ 54 5 (SqRed⁺ 52 2 s)
      module B = BinarySectionPair.Along (AdamsTerms.At.red-two I.Z 59) idGroupHom idGroupHom
          x y Left.test Right.test Left.first Left.second Right.first Right.second
      abstract
        covers : (z : fst (H I.Z 59)) → has B.source z
        covers = R43HighSpan.Degree59.all B.source B.fixes₁ B.fixes₂

        sq-1-7-52 : (x : E 52) → Sq⁺ 59 1 (Sq⁺ 52 7 x) ≡ 0ₖ 60
        sq-1-7-52 = adem 52 1 7 tt

        sq-1-5-54 : (x : E 54) → Sq⁺ 59 1 (Sq⁺ 54 5 x) ≡ 0ₖ 60
        sq-1-5-54 = adem 54 1 5 tt

        scaled : (x : E 59) → Sq⁺ 59 1 x ≡ 0ₖ 60 →
          (i : Bool) → Sq⁺ 59 1 (scale 59 x i) ≡ 0ₖ 60
        scaled x p false = Sq⁺-zero 59 1
        scaled x p true = p

    a b : typ I.Z → E 59
    a t = Sq⁺ 52 7 (fst I.s t)
    b t = Sq⁺ 54 5 (Sq⁺ 52 2 (fst I.s t))
    module Choose (z : fst (H I.Z 59)) where
      i = fst Left.test z
      j = fst Right.test z
      w : typ I.Z → E 59
      w t = add 59 (scale 59 (a t) i) (scale 59 (b t) j)
      abstract
        represents : A.class w ≡ z
        represents = A.plus (λ t → scale 59 (a t) i) (λ t → scale 59 (b t) j)
          ∙ cong₂ _+ₕ∙_ (A.scaled a i ∙ cong (λ u → FB.scale I.Z 59 u i)
            (Classes.D.pointed 58 I.Z (Sq⁺∙ 52 7 ∘∙ I.s)))
            (A.scaled b j ∙ cong (λ u → FB.scale I.Z 59 u j)
              (Classes.D.pointed 58 I.Z (Sq⁺∙ 54 5 ∘∙ (Sq⁺∙ 52 2 ∘∙ I.s))))
          ∙ covers z

        erase : (t : typ I.Z) → Sq⁺ 59 1 (w t) ≡ 0ₖ 60
        erase t = Sq⁺-additive 59 1 _ _ ∙ cong₂ (add 60)
          (scaled (a t) (sq-1-7-52 (fst I.s t)) i)
          (scaled (b t) (sq-1-5-54 (Sq⁺ 52 2 (fst I.s t))) j)
          ∙ rUnitₖ {G = ℤ/2} 60 _

  open import Cubical.Data.Bool using (Bool; false)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import PointwiseAdem using (E; add)
  open import EMTrackTest using (module At; module F)
  open import AdamsTerms using (H)
  import R43FoldClasses as Classes
  open IsGroupHom
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
  open import SuspendedProjectiveClass using (K)
  import EMTrackMark as Marks
  import Cubical.HITs.SetTruncation as ST
  import EMTrackSquares
  import EMTrackReindex
  open import TowerProbeBase using (B)
  import SuspendedProjectiveIntegral as Section
  import SuspendedEvenSection as Even
  import EvenProjectiveSection
  import MarkedOddSquare

  open import Cubical.Data.Bool using (true)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
  import ProjectiveOverlap
  open import R43HighSpan using (module I)
  open import R43ProjectiveTest using (V; test; gap53)
  import R43ProjectiveMark as Mark
  import TowerProbeSecond as Second
  open import R43HighCharacter using (module J; test₀; test₁; computed)
  module Words = R43HighDecomposition
  import EMTrackTransport as Transport
  import R43ThirdIntegral as Third
  import R43IntegralTriangles as Tri
  open import R43Fold using (scale)

  private
    module A = EMTrackReindex.On 57 I.Z
    module N = Marks.Over.AtTest 57 I.Z test₁
    module B₀ = Marks.Over.AtTest 58 I.Z test₀
    module T₀ = Marks.Over.AtTest 57 V test
    module M = Transport.On.Along 57 V test
    module R = EMTrackReindex.On.AtMark 57 V test
    gap51 : (x : fst (H V 51)) → x ≡ 0ₕ∙ 51
    gap51 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
      (ProjectiveOverlap.clear 48 1 (K 51) (isConnectedEM 51) (hLevelEM ℤ/2 51) f)

    module G = MarkedOddSquare.On 50 V
      (Even.Over.section B 2 48 (λ y → EvenProjectiveSection.pair 1 (ST.map fst y))) gap51
    module H₀ = MarkedOddSquare.On 52 V
      (Even.Over.section B 4 48 (λ y → EvenProjectiveSection.pair 2 (ST.map fst y))) gap53
    Z = Third.From.Z
    module W = Words.Choose (Classes.On.In.class I.Z 58 Z)
    abstract
      scaled : {f : typ V → E 59} → T₀.Null f → (i : Bool) → T₀.Null (λ x → scale 59 (f x) i)
      scaled m false = T₀.fixed (λ _ → refl)
      scaled m true = m

      word : T₀.Null (λ t → W.w (fst Mark.point t))
      word = R.add-null
        (scaled (G.Along.null 7 test tt (λ t → fst I.s (fst Mark.point t))) W.i)
        (scaled (H₀.Along.null 5 test tt (λ t → Sq⁺ 52 2 (fst I.s (fst Mark.point t)))) W.j)

      comparison : N.Mark Z W.w
      comparison = A.AtMark.restrict test₁ Mark.point test computed
        (A.compare Z W.w (sym W.represents)) (T₀.connect Mark.mark (M.reverse word))

  primary : typ I.Z → E 60
  primary x = Third.Compare.value (Tri.U x) (Third.J₀ x)
  module Measured = Marks.Over.AtTest 58 (K 51) Second.χv′
  abstract
    along : B₀.Null primary
    along = B₀.connect (B₀.fixed Third.From.formula)
      (B₀.connect (EMTrackSquares.On.Along.transfer 57 1 I.Z test₀ comparison) (B₀.fixed W.erase))

    calibrated : Measured.Null (λ x → primary (fst J.β x))
    calibrated = Transport.On.Along.apply 58 (K 51) Second.χv′ J.β along

private module R43ThirdChange where
  -- Vary the last comparison in the secondary operation. Its effect
  -- is exactly the third square of the coordinate of the change.
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
  open import PointwiseAdem using (E; add)
  import SqFreeLoops
  import EMTrackClass
  module Δ (k : ℕ) = EMTrackClass.At ℤ/2 k
  open import R43IntegralTriangles using (module D55; P; Q; R)
  import R43ThirdIntegral as Third

  open import R43IntegralTriangles using (third58; zero)
  abstract
    on-tracks : {x y : E 58} (p q : x ≡ y) →
      Δ.δ 59 (cong Q p) (cong Q q) ≡ Sq⁺ 57 3 (Δ.δ 56 p q)
    on-tracks p q = cong (λ f → Δ.δ 59 (cong f p) (cong f q))
      (funExt third58) ∙ SqFreeLoops.At.tracks 57 3 p q

    change : (z : typ D55.Z) (t t′ : P z ≡ 0ₖ 58) →
      Third.Compare.value z t′ ≡ add 60 (Third.Compare.value z t) (Sq⁺ 57 3 (Δ.δ 56 t t′))
    change z t t′ = Δ.combine 59 (Third.erase z) (cong Q t ∙ zero) (cong Q t′ ∙ zero)
      ∙ cong (add 60 (Third.Compare.value z t))
        (Δ.suffix 59 (cong Q t) (cong Q t′) zero ∙ on-tracks t t′)

open import Cubical.Data.Bool using (Bool)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
import Cubical.HITs.PropositionalTruncation as T
open import PointwiseAdem using (E; add)
open import EMTrackTest using (module At; module F)
import AdamsTerms
open IsGroupHom
open import SuspendedProjectiveClass using (K)

open import R43IntegralTriangles using (module D55; U; P)
import R43ThirdIntegral as Third

import R43HighChange as Change
module Calibration = R43HighCalibration
open import R43HighCharacter using (module J)
import TowerProbeSecond as Second
import EMTrackArithmetic

module M = Calibration.Measured
module N = EMTrackArithmetic.On 58 (K 51) Second.χv′
module R = N.R
module C = Change.C
standard : E 51 → typ D55.Z
standard x = U (fst J.β x)

module On (z : E 51 → typ D55.Z) (t : (x : E 51) → P (z x) ≡ 0ₖ 58)
    (align : (x : E 51) → z x ≡ standard x) where
  private
    h : (x : E 51) → P (standard x) ≡ 0ₖ 58
    h x = subst (λ u → P u ≡ 0ₖ 58) (align x) (t x)
    a : (x : E 51) → P (standard x) ≡ 0ₖ 58
    a x = Third.J₀ (fst J.β x)
    delta : E 51 → E 57
    delta x = R43ThirdChange.Δ.δ 56 (a x) (h x)
    pair = Change.calibrate delta
    abstract
      shift : {z z′ : typ D55.Z} (p : z ≡ z′) (s : P z ≡ 0ₖ 58) →
        Third.Compare.value z s ≡ Third.Compare.value z′ (subst (λ u → P u ≡ 0ₖ 58) p s)
      shift {z} p s = J (λ u q → Third.Compare.value z s ≡
          Third.Compare.value u (subst (λ u → P u ≡ 0ₖ 58) q s))
        (cong (Third.Compare.value z) (sym (substRefl {B = λ u → P u ≡ 0ₖ 58} s))) p

  bit : Bool
  bit = fst pair
  abstract
    mark : M.Mark (λ x → Third.Compare.value (z x) (t x)) (C.term bit)
    mark = M.connect (M.fixed λ x → shift (align x) (t x) ∙ R43ThirdChange.change (standard x) (a x) (h x))
      (N.drop-left Calibration.calibrated (snd pair))
