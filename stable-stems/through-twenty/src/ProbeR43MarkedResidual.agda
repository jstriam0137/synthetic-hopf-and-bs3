{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43MarkedResidual where

-- The main calibration. Whenever the residual has a mere null
-- on the comparison fibre, it has a distinguished measurement
-- against the prescribed degree-59 character.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T

private module ProbeR43HighMatch where
  -- Match the two measurements on the degree-51 axis by comparing
  -- their classes. Their paths have already been fixed on this axis.
  open import Cubical.Data.Bool using (Bool)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
  open import PointwiseAdem using (E; add)
  open import EMTrackTest using (module At; module F)
  open import AdamsTerms using (H)
  import R43FoldClasses as Classes
  open IsGroupHom
  open import SuspendedProjectiveClass using (K)

  open import TowerProbeComparison using (X; module I)
  open import ProbeComparisonEntries using (jv; χ)
  open import ProbeCalibrationAxes using (fromᵥ)
  open import ProbeCalibratedBasis using (Y)
  open import ProbeR43Letters using (q)
  open import ProbeR43Square using (Bridge)
  import ProbeR43High as V₀
  import R43HighChange as Change
  import ProbeR43HighWords as High
  import EMTrackArithmetic as Arith

  open import ProbeR43HighInput using (term; along; module A; module M; mark)
  open import ProbeR43Representative using (Representative; rep; reads; high; left; right; module Left; module Right)
  open import ProbeR43Projective using (U; ju; module AtP; module AtU)
  open import ProbeComparisonEntries using (jp)
  open import TowerProbe using (P)

  module D = Classes.D 59
  module On (h : Bridge) (i : Bool)
      (z : fst (H Y 60)) (s : Representative z) where
    private
      a = term h i
      b = fst (rep s ∘∙ q)
      k = V₀.On.bit h
      l = Change.C.term k
      module C = Classes.On.In (K 51) 59
      r : E 51 → E 60
      r x = a (fst jv x)
      t : E 51 → E 60
      t x = b (fst jv x)

      abstract
        measured : C.class r ≡ C.class l
        measured = T.rec (squash₂ (C.class r) (C.class l)) (λ p → cong C.class (funExt p))
          (fst (snd (mark h i)))

        ordinary : C.class t ≡ fst High.pull z
        ordinary = cong C.class (funExt λ x → cong (fst (rep s)) (along x))
          ∙ D.pointed (K 51) (rep s ∘∙ fromᵥ)
          ∙ cong (fst High.pull) (reads s)

        target : (x : E 51) → t x ≡ High.standard (fst High.pull z) x
        target x = cong (fst (rep s)) (along x) ∙ high s x

    abstract
      match : D.class X a ≡ D.class X b → M.Mark r t
      match e = M.connect (mark h i) (M.fixed λ x → sym (target x
        ∙ cong (λ u → High.standard u x) (sym ordinary ∙ sym same ∙ measured)
        ∙ High.on-axis k x))
        where
        same : C.class r ≡ C.class t
        same = D.natural jv a ∙ cong (coHomFun∙ 60 jv) e ∙ sym (D.natural jv b)

      projective : AtP.A.M.Mark (λ x → a (fst jp x)) (λ x → b (fst jp x))
      projective = Arith.On.compare 58 P AtP.ψ
        (Left.R.add-null (Left.scaled (Left.axis (fst (χ ∘∙ jp))) i) (AtP.For.mark h)) (left s)

      integral : AtU.A.M.Mark (λ x → a (fst ju x)) (λ x → b (fst ju x))
      integral = Arith.On.compare 58 U AtU.ψ
        (Right.R.add-null (Right.scaled (Right.axis (fst (χ ∘∙ ju))) i) (AtU.For.mark h)) (right s)

private module ProbeR43TrackAssembly where
  -- A measurement on each of the three active axes combines into
  -- the chosen character on W. This does not require the projective
  -- and integral tests to be jointly injective on cohomology.
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import PointwiseAdem using (E; add)
  open import EMTrackTest using (module F)
  open import AdamsTerms using (H)
  open IsGroupHom
  open import SuspendedProjectiveClass using (K)
  import EMTrackMark as Marks
  import EMTrackReindex
  import EMTrackTransport

  open import TowerProbeComparison using (X)
  open import ProbeComparisonEntries using (jp; jv; iG; ic)
  open import ProbeR43Projective using (u; ju; module AtP; module AtU)
  open import TowerProbe using (ip; iv)
  open import ProbeWideMark using (W; π; character; agrees)
  open import ProbeCharacter using (map; sum)
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  import ProbeJointCharacter as Joint
  import ProbeCharacterInputs as Inputs
  import ProbeFirstMonomial as Mon
  import TowerProbeSecond as Second

  module I = Inputs.Given Mon.pair
  module J = Joint.With AtP.ψ Second.χv′ I.i
  module S = EMTrackReindex.On 58 X
  module M = Marks.Over.AtTest 58 X J.test
  module V = Marks.Over.AtTest 58 (K 51) Second.χv′
  module R = Marks.Over.AtTest 58 W character
  module L = EMTrackTransport.On.Along 58 W character
  open S.A.D.On X using (Track)
  private
    module A = Exact.Functor ℤ/2 59
    first = map jp AtP.ψ
    second = map jv Second.χv′
    third = map ju AtU.ψ
    whole = sum first second
    abstract
      combine : (x : fst (H X 59)) → fst J.test x ≡ fst whole x F.+ fst third x
      combine x = cong₂ F._+_
        (cong₂ F._+_ (cong (fst AtP.ψ) (A.compose ip iG x))
          (cong (fst Second.χv′) (A.compose iv iG x)))
        (cong (fst AtU.ψ) (A.compose u ic x))

  abstract
    assemble : (a b : typ X → E 60) → T.∥ Track a b ∥₁ →
      AtP.A.M.Mark (λ x → a (fst jp x)) (λ x → b (fst jp x)) →
      V.Mark (λ x → a (fst jv x)) (λ x → b (fst jv x)) →
      AtU.A.M.Mark (λ x → a (fst ju x)) (λ x → b (fst ju x)) → M.Mark a b
    assemble a b e p v l = S.combine J.test whole third combine
      (S.combine whole first second (λ _ → refl)
        (S.AtMark.restrict first jp AtP.ψ (λ _ → refl) e p)
        (S.AtMark.restrict second jv Second.χv′ (λ _ → refl) e v))
      (S.AtMark.restrict third ju AtU.ψ (λ _ → refl) e l)

    restrict : (a b : typ X → E 60) → M.Mark a b →
      R.Mark (λ w → a (fst π w)) (λ w → b (fst π w))
    restrict a b m = L.apply π (S.same (map π character) J.test agrees m)

private module ProbeR43UniversalBoundary where
  -- Absorb the remaining integral coefficient into κ₂. A single
  -- pointed representative on Y will now handle the whole boundary.

  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Data.Bool using (Bool; false; true)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
  open import AdamsTerms using (H; module At)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact

  private module ProbeR43Boundary where
    -- Select a preimage on the comparison object and then read the
    -- remaining base coefficient. Only kernel membership is assumed.
    open IsGroupHom

    open import ProbeR43Fibre using (module A)
    open A using (π; to-X; f; r)
    open import ProbeR43Letters using (q)
    open import ProbeCalibratedBasis using (Y; R; module S)
    open import TowerProbeComparison using (X; module I)
    open import ChosenProbe using (c; reads)
    open import ProbePairWitness using (b)
    open import FibreBinaryBoundary using (scale)
    import ProbePlusComparison
    import ProbeComparisonRange as Range
    import ProbeJointChoice
    import ProbeBeforeSeven as Pre
    import StableFiberPullback as Pull
    private
      module D = ProbePlusComparison.On (c , reads)
      module F = Exact.Functor ℤ/2 60

    import ProbeR43Retraction as Choice
    import ProbeR43BaseKernel as Base

    letters : AbGroupHom (H Y 60) (H X 60)
    letters = coHomHom∙ 60 q
    expression : fst (H Y 60) → Bool → fst (H X 60)
    expression y i = fst letters y +ₕ∙ scale X 60 Base.integralWord i
    Solution : fst (H X 60) → Type
    Solution z = Σ[ y ∈ fst (H Y 60) ] Σ[ i ∈ Bool ] expression y i ≡ z

    private
      module G₀ = AbGroupStr (snd (H X 60))
      module B = AbGroupStr (snd (H A.D 60))
      pullback : AbGroupHom (H X 60) (H A.D 60)
      pullback = coHomHom∙ 60 to-X
      abstract
        lift-class : (x : fst (H X 60)) → coHomFun∙ 60 π x ≡ 0ₕ∙ 60 →
          Σ[ y ∈ fst (H Y 60) ] fst Choice.map y ≡ fst pullback x
        lift-class x h = Choice.choose (fst pullback x)
          (Pull.At.Range.from-target 40 f (isConnectedSubtr 42 4 D.middle) ProbeJointChoice.connected
            ℤ/2 60 (21 , refl) (fst pullback x) (F.compose r to-X x ∙ h))

        finish : (x : fst (H X 60)) (y : fst (H Y 60)) → fst Choice.map y ≡ fst pullback x → Solution x
        finish x y e = y , fst Base.test z ,
          cong (u +ₕ∙_) (Base.kernel z killed)
            ∙ G₀.+Assoc u u x ∙ cong (_+ₕ∙ x) (At.red-two X 60 u) ∙ G₀.+IdL x
          where
          u z : fst (H X 60)
          u = fst letters y
          z = u +ₕ∙ x
          killed : fst pullback z ≡ 0ₕ∙ 60
          killed = pres· (snd pullback) u x ∙ cong (B._+ fst pullback x)
            (F.compose to-X q y ∙ e) ∙ At.red-two A.D 60 (fst pullback x)

    abstract
      solve : (x : fst (H X 60)) → coHomFun∙ 60 π x ≡ 0ₕ∙ 60 → Solution x
      solve x h = finish x (fst (lift-class x h)) (snd (lift-class x h))

  open IsGroupHom

  open import ProbeR43Fibre using (module A)
  open A using (π; r)
  open import ProbeR43Letters using (q)
  open import ProbeCalibratedBasis using (Y; R; κ₂; module S)
  open import TowerProbeComparison using (X; g; module I)
  open import ChosenProbe using (c; reads)
  open import ProbePairWitness using (b)
  open import FibreBinaryBoundary using (scale)
  import ProbePlusComparison
  import ProbeComparisonRange as Range
  import ProbeBeforeSeven as Pre
  import ProbeR43Square
  private
    module D = ProbePlusComparison.On (c , reads)
    module F = Exact.Functor ℤ/2 60

  open import TowerProbeEquations using (module C) renaming (module I to J)
  open ProbeR43Boundary using (letters; Solution; solve)
  open import ProbeR43BaseKernel using (integralWord)
  private
    module Square = ProbeR43Square
    abstract
      right : Square.Bridge → coHomFun∙ 55 q R ≡ coHomFun∙ 55 g C.h
      right h = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55)
        (funExt λ x → cong snd (Square.square h x)))
        ∙ cong (coHomFun∙ 55 g) reads

      agrees : coHomFun∙ 55 q R ≡ coHomFun∙ 55 g C.h
      agrees = T.rec (squash₂ (coHomFun∙ 55 q R) (coHomFun∙ 55 g C.h)) right Square.exists

      correction : (i : Bool) → fst letters (S.scale κ₂ i) ≡ scale X 60 integralWord i
      correction false = pres1 (snd letters)
      correction true = SqRed⁺-natural 55 5 q R ∙ cong (SqRed⁺ 55 5) agrees
        ∙ sym (SqRed⁺-natural 55 5 g C.h)

      combine : (x : fst (H X 60)) → Solution x → Σ[ y ∈ fst (H Y 60) ] fst letters y ≡ x
      combine x (y , i , h) = (y +ₕ∙ S.scale κ₂ i) , pres· (snd letters) y (S.scale κ₂ i)
        ∙ cong (fst letters y +ₕ∙_) (correction i) ∙ h

  abstract
    choose : (x : fst (H X 60)) → coHomFun∙ 60 π x ≡ 0ₕ∙ 60 → Σ[ y ∈ fst (H Y 60) ] fst letters y ≡ x
    choose x e = combine x (solve x e)

open import Cubical.Data.Bool using (Bool)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import PointwiseAdem using (E; add)
open import EMTrackTest using (module F)
open import AdamsTerms using (H)
import R43FoldClasses as Classes
open IsGroupHom
open import R43Fold using (scale)

open import TowerProbeComparison using (X)
open import ProbeR43Square using (Bridge; module With)
open import ProbeR43Letters using (q)
open import ProbeCalibratedBasis using (Y)
open import ProbeWideMark using (W; π)
open import ProbeR43Representative using (Representative; rep; reads; choose)
open import ProbeR43HighInput using (term; axis)
open ProbeR43TrackAssembly using (module S; module M; module R; assemble; restrict)
module Match = ProbeR43HighMatch
import ProbeR43Joined as Joined
module Boundary = ProbeR43UniversalBoundary

module D = Classes.D 59

module On (h : Bridge) (i : Bool) where
  a : typ X → E 60
  a = term h i
  residual : typ W → E 60
  residual w = add 60 (scale 60 (axis (fst π w)) i) (With.defect h (fst π w))
  Null = (w : typ W) → residual w ≡ 0ₖ 60

  private
    x : fst (H X 60)
    x = D.class X a
    abstract
      formula : (w : typ W) → residual w ≡ a (fst π w)
      formula w = cong (add 60 (scale 60 (axis (fst π w)) i)) (Joined.On.formula h w)
      vanishes : Null → coHomFun∙ 60 π x ≡ 0ₕ∙ 60
      vanishes p = sym (D.natural π a) ∙ cong (D.class W)
        (funExt λ w → sym (formula w) ∙ p w) ∙ D.pointed W (const∙ _ _)
    module Given (z : fst (H Y 60)) (e : coHomFun∙ 60 q z ≡ x) (t : Representative z) where
      b : typ X → E 60
      b = fst (rep t ∘∙ q)
      module L = Match.On h i z t
      abstract
        same : D.class X a ≡ D.class X b
        same = sym (D.pointed X (rep t ∘∙ q) ∙ cong (coHomFun∙ 60 q) (reads t) ∙ e)
        lifted : M.Mark a b
        lifted = assemble a b (S.compare a b same) L.projective (L.match same) L.integral
        solution : R.Null residual
        solution = R.connect (R.fixed formula) (R.connect (restrict a b lifted)
          (R.fixed λ w → cong (fst (rep t)) (snd w) ∙ snd (rep t)))

  abstract
    mark : T.∥ Null ∥₁ → R.Null residual
    mark p = Given.solution (fst pair) (snd pair) (choose (fst pair))
      where
      pair : Σ[ z ∈ fst (H Y 60) ] coHomFun∙ 60 q z ≡ x
      pair = Boundary.choose x (T.rec (squash₂ (coHomFun∙ 60 π x) (0ₕ∙ 60)) vanishes p)
