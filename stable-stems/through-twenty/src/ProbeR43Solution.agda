{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43Solution where

-- All solutions on the comparison fibre have the following form.
-- Their primary parts live on the original product X. The coefficient
-- of τ agrees with that of ι, and Sq¹ τ is free.

import BinaryFrames
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.SetTruncation using (∣_∣₂)

private module R43Solution where
  -- A solution has a primary part, one paired secondary coefficient
  -- and a harmless first square. The same coefficient occurs in both entries.

  private module R43MatchingBits where
    -- The third-row equation equates the two transgression coefficients.

    private module R43Compatibility where
      -- The secondary coefficients agree. The two separate terms in
      -- the relation have the same nonzero boundary Sq⁹ Sq¹ q₃.

      open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
      open import Cubical.Relation.Nullary using (¬_)

      private module R43Nonzero where
        -- A witness to nonvanishing is the corresponding coefficient in
        -- the admissible basis, evaluated after Adem reduction.
        open import Cubical.Data.Bool using (Bool; false; true; true≢false)
        open import Cubical.Data.List.Base using ([]; _∷_)
        open import Cubical.Data.Unit using (tt)
        open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
        open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
        open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
        open import SuspendedProjectiveClass using (K)
        open import SteenrodCoefficient using (module Window)
        import SingleEMBasis
        open IsGroupHom

        u51 = ∣ idfun∙ (K 51) ∣₂

        abstract
          detected : ¬ (SqRed⁺ 52 9 (SqRed⁺ 51 1 u51) ≡ 0ₕ∙ 61)
          detected z = true≢false (sym (E.compute 2 word tt) ∙ sym (E.project word refl)
            ∙ cong (fst (fst test)) (transportRefl (SqRed⁺ 52 9 (SqRed⁺ 51 1 u51)) ∙ z)
            ∙ pres1 (snd (fst test)))
            where
            module A = Window 50 10
            word : Word
            word = 9 ∷ 1 ∷ []
            value : Word → Bool
            value (9 ∷ 1 ∷ []) = true
            value _ = false
            test : Σ[ χ ∈ A.Test ] A.Acts χ value
            test = A.extend (SingleEMBasis.Window.extend 50 10 (40 , refl)) value
            module E = A.Read (fst test) value (snd test)

      open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
      open import Cubical.Data.Bool using (Bool; false; true)
      open import Cubical.Data.Empty using (rec)
      open import Cubical.Algebra.AbGroup.Base
      open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
      open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
      open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
      open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; coHomFun∙; coHomHom∙)
      open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
      open import ProbeCalibratedBasis using (Y; top; R)
      open import AdamsTerms using (H; module At)
      open import TwentyRelativeDomain using (K)
      import ProbeAdem
      import ProbeDecoder
      import PointwiseRotation

      open IsGroupHom

      A : fst (H Y 54) → fst (H Y 61)
      A x = SqRed⁺ 57 4 (SqRed⁺ 55 2 (SqRed⁺ 54 1 x))
      C : fst (H Y 54) → fst (H Y 61)
      C = SqRed⁺ 54 7
      B : fst (H Y 55) → fst (H Y 61)
      B y = SqRed⁺ 56 5 (SqRed⁺ 55 1 y)

      T = SqRed⁺ 54 1 top
      U = ProbeDecoder.At.scale (H Y 54) (At.red-two Y 54)
      V = ProbeDecoder.At.scale (H Y 55) (At.red-two Y 55)

      private
        module G = AbGroupStr (snd (H Y 61))
        module F = AbGroupStr (snd (H Y 55))
        β : AbGroupHom (H Y 55) (H Y 61)
        β = compGroupHom (SqRed⁺Hom 55 1) (SqRed⁺Hom 56 5)
        insert : K 51 →∙ Y
        insert = (λ x → x , pt (K 53) , pt (K 59)) , refl

        abstract
          nonzero : ¬ (B R ≡ 0ₕ∙ 61)
          nonzero e = R43Nonzero.detected
            (sym (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 61)
              (funExt λ x → PointwiseRotation.joint x (pt (K 53)))))
             ∙ cong (coHomFun∙ 61 insert) e ∙ pres1 (snd (coHomHom∙ 61 insert)))

          joint : A top G.+ (B R G.+ C top) ≡ G.0g
          joint = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 61)
            (funExt λ t → PointwiseRotation.cancel (fst t) (fst (snd t))))

          cancel : (x y : fst (H Y 61)) → x G.+ y ≡ G.0g → x ≡ y
          cancel = BinaryFrames.ZeroSum.cancel (H Y 61) (At.red-two Y 61)

          split : A top G.+ C top ≡ B R
          split = cancel (A top G.+ C top) (B R) (sym (G.+Assoc (A top) (C top) (B R))
            ∙ cong (A top G.+_) (G.+Comm (C top) (B R)) ∙ joint)

          zero : A (0ₕ∙ 54) G.+ C (0ₕ∙ 54) ≡ G.0g
          zero = cong₂ G._+_
            (cong (SqRed⁺ 57 4) (cong (SqRed⁺ 55 2) (pres1 (snd (SqRed⁺Hom 54 1)))
              ∙ pres1 (snd (SqRed⁺Hom 55 2))) ∙ pres1 (snd (SqRed⁺Hom 57 4)))
            (pres1 (snd (SqRed⁺Hom 54 7))) ∙ G.+IdL _

          ignore : (j k : Bool) → B (V T j F.+ V R k) ≡ B (V R k)
          ignore j k = pres· (snd β) _ _ ∙ cong (G._+ B (V R k)) (vanishes j) ∙ G.+IdL _
            where
            vanishes : (i : Bool) → B (V T i) ≡ G.0g
            vanishes false = pres1 (snd β)
            vanishes true = cong (SqRed⁺ 56 5) (ProbeAdem.Rotation.closed-at Y 54 top)
              ∙ pres1 (snd (SqRed⁺Hom 56 5))

          unique : (i k : Bool) → A (U top i) G.+ C (U top i) ≡ B (V R k) → i ≡ k
          unique false false _ = refl
          unique false true h = rec (nonzero (sym h ∙ zero))
          unique true false h = rec (nonzero (sym split ∙ h ∙ pres1 (snd β)))
          unique true true _ = refl

      abstract
        compatible : (i j k : Bool) →
          A (U top i) G.+ (B (V T j F.+ V R k) G.+ C (U top i)) ≡ G.0g → i ≡ k
        compatible i j k e = unique i k (cancel _ _
          (sym (G.+Assoc _ _ _) ∙ cong (A (U top i) G.+_) (G.+Comm _ _) ∙ e) ∙ ignore j k)

    open import Cubical.Data.Bool using (Bool)
    open import Cubical.Data.Nat using (zero)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
    open import AdamsTerms using (H; module At)
    open import SuspendedProjectiveClass using (K)
    open IsGroupHom

    open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
    open import Cubical.Foundations.Equiv using (retEq)
    open import Cubical.Homotopy.Connected using (isConnected)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ∙_)
    open import ProbeCalibratedBasis using (Y; top; R)
    open import ProbeRotationColumns using (expression)
    open import FibreBinaryBoundary using (module On)
    module Test = R43Compatibility
    import StableFiberCohomology as LES
    import FibreBoundaryNaturality as Natural

    module Over {D : Pointed₀} (f : D →∙ Y)
        (d : isConnected 42 (typ D)) (c : isConnected 43 (typ Y)) where
      W = fiber∙ f
      module N = Natural.Over f using (Boundary; square)
      module L = LES.At.Range 40 f d c ℤ/2 60 (21 , refl) using (module D; module High)
      module B = On.AtDegree f 60 using (plus)

      abstract
        reads : (x : fst (H W 53)) (y : fst (H W 54))
          (s : fst (H Y 54)) (t : fst (H Y 55)) →
          N.Boundary 53 x s → N.Boundary 54 y t →
          N.Boundary 60 (expression {W} x y) (Test.A s +ₕ∙ (Test.B t +ₕ∙ Test.C s))
        reads x y s t a b = B.plus
          (N.square 56 4 _ _ (N.square 54 2 _ _ (N.square 53 1 x s a)))
          (B.plus (N.square 55 5 _ _ (N.square 54 1 y t b)) (N.square 53 7 x s a))

        detect : (v : fst (H W 60)) (u : fst (H Y 61)) → N.Boundary 60 v u →
          v ≡ 0ₕ∙ 60 → u ≡ 0ₕ∙ 61
        detect v u e h = sym (retEq (fst L.High.iso) u) ∙ cong L.High.down
            (e ∙ cong (fst L.D.connecting) h ∙ pres1 (snd L.D.connecting))
          ∙ sym (cong L.High.down (pres1 (snd L.High.iso))) ∙ retEq (fst L.High.iso) _

        same : (x : fst (H W 53)) (y : fst (H W 54))
          (i j k : Bool) → N.Boundary 53 x (Test.U top i) →
          N.Boundary 54 y (Test.V Test.T j +ₕ∙ Test.V R k) →
          expression {W} x y ≡ 0ₕ∙ 60 → i ≡ k
        same x y i j k a b h = Test.compatible i j k
          (detect (expression {W} x y) _ (reads x y _ _ a b) h)

  open import Cubical.Data.Bool using (Bool)
  open import Cubical.Data.Nat using (zero)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
  open import AdamsTerms using (H; module At)
  open import SuspendedProjectiveClass using (K)
  open IsGroupHom

  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Homotopy.Connected using (isConnected)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ∙_)
  open import ProbeCalibratedBasis using (Y; top; R)
  open import ProbeRotationColumns using (expression)
  open import FibreBinaryBoundary using (scale; module On)
  open import BinarySubspace
  import BinaryAdjoin
  import FibreBoundaryNaturality as Natural

  import R43Coordinates

  module Over {D X : Pointed₀} (f : D →∙ Y) (p : D →∙ X)
      (d : isConnected 42 (typ D)) (c : isConnected 43 (typ Y))
      (τ : fst (H (fiber∙ f) 53)) (ι : fst (H (fiber∙ f) 54))
      (first : Natural.Over.Boundary f 53 τ top) (second : Natural.Over.Boundary f 54 ι R) where
    module A = R43Coordinates.Over f p d c using (module N; W; π)
    open A using (W; π)
    module B = R43MatchingBits.Over f d c using (same)
    module M = On.AtDegree f 53 using (by; extra)
    module L = On.AtDegree f 54 using (by; extra; plus)
    module G = AbGroupStr (snd (H W 54))
    module I₁ = BinaryAdjoin.Image (coHomHom∙ {G = ℤ/2} 53 π) using (space)
    module I₂ = BinaryAdjoin.Image (coHomHom∙ {G = ℤ/2} 54 π) using (space)
    module P = BinaryAdjoin.Over (At.red-two W 53) I₁.space τ using (space)
    module Q = BinaryAdjoin.Over (At.red-two W 54) I₂.space (SqRed⁺ 53 1 τ) using (space)
    module V = BinaryAdjoin.Over (At.red-two W 54) Q.space ι using (space)
    α : fst (H X 53) → Bool → fst (H W 53)
    α x i = coHomFun∙ 53 π x +ₕ∙ scale W 53 τ i
    β : fst (H X 54) → Bool → Bool → fst (H W 54)
    β y j k = coHomFun∙ 54 π y +ₕ∙ (scale W 54 (SqRed⁺ 53 1 τ) j +ₕ∙ scale W 54 ι k)

    Form : fst (H W 53) → fst (H W 54) → Type
    Form a b = Σ[ x ∈ fst (H X 53) ] Σ[ y ∈ fst (H X 54) ]
      Σ[ i ∈ Bool ] Σ[ j ∈ Bool ] (α x i ≡ a) × (β y j i ≡ b)

    abstract
      combine : (x : fst (H X 53)) (y : fst (H X 54))
        (i j k : Bool) → expression {W} (α x i) (β y j k) ≡ 0ₕ∙ 60 → i ≡ k
      combine x y i j k = B.same (α x i) (β y j k) i j k
        (M.extra p x _ _ (M.by first i))
        (L.extra p y _ _ (L.plus (L.by (A.N.square 53 1 τ top first) j) (L.by second k)))

      reduce : (a : fst (H W 53)) (b : fst (H W 54)) → expression {W} a b ≡ 0ₕ∙ 60 →
        has P.space a → has V.space b → T.∥ Form a b ∥₁
      reduce a b eq pa pb = T.rec T.squash₁ (λ { (v , i , r , e) →
        T.rec T.squash₁ (λ { (x , u) → T.rec T.squash₁ (λ { (w , k , t , h) →
          T.rec T.squash₁ (λ { (g , j , im , l) → T.map (λ { (y , m) →
            let s : α x i ≡ a
                s = cong (_+ₕ∙ scale W 53 τ i) u ∙ e
                z : β y j k ≡ b
                z = G.+Assoc _ _ _ ∙ cong (G._+ scale W 54 ι k)
                  (cong (G._+ scale W 54 (SqRed⁺ 53 1 τ) j) m ∙ l) ∙ h
                same = combine x y i j k (cong₂ (expression {W}) s z ∙ eq)
            in x , y , i , j , s , cong (β y j) same ∙ z }) im }) t }) pb }) r }) pa

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; isInjective)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as T
open import AdamsTerms using (H)
open import ProbeRotationColumns using (expression)
open import ProbeCalibratedBasis using (Y; top)
open import ProbeComparisonRanks using (Line)
open import ProbeR43Fibre using (τ; ι; boundary₁; boundary₂) renaming (module A to V)
open import ProbeComparisonProduct using (module Along)
open import ProbeRotationSignals using (module Ground)
open import ChosenProbe using (c; reads)
open import PointwiseProbeNull using (module P)
open import TowerProbe using (G)
open import TowerProbeComparison using (module I)

import R43Coordinates
import ProbePlusComparison
import ProbeChosenIntegral as T₀
import TowerProbeBaseKernel
import ProbeSecondaryClass as S
import ProbeComparisonRange as Range
import ProbeComparisonRetract
import ProbeCharacterInputs
import ProbeJointChoice
import ProbeCalibratedSpace
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact

open V using (W; f; to-X)
private
  module A = ProbeCalibratedSpace.Using T₀.chosen using (q)
  module Transfer = ProbeComparisonRetract.Using T₀.chosen using (line)
  module D = ProbePlusComparison.On (c , reads) using (base; middle; module At)
  module K = TowerProbeBaseKernel.From (c , reads) using (mono54; onto53)
  module F = Exact.Functor ℤ/2 54 using (compose)
  open P using (U⁺; project)
  module K₁ = Along 53 (27 , refl) {U⁺} {G} {I.Z} D.base Range.source Range.integral project
    using (onto)
  module K₂ = Along 54 (26 , refl) {U⁺} {G} {I.Z} D.base Range.source Range.integral project
    using (mono)
  small = isConnectedSubtr 42 4 D.middle
  large = ProbeJointChoice.connected
  abstract
    onto : isSurjective (coHomHom∙ {G = ℤ/2} 53 to-X)
    onto = K₁.onto (D.At.cover 53 7 refl (28 , refl) K.onto53)

    mono : isInjective (coHomHom∙ {G = ℤ/2} 54 to-X)
    mono = K₂.mono (D.At.inject 54 6 refl (27 , refl) K.mono54)

    high : (x : fst (H Y 54)) → coHomFun∙ 54 f x ≡ 0ₕ∙ 54 → Line top x
    high x e = subst (λ u → Line u x)
      (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) refl))
      (Transfer.line ProbeCharacterInputs.high x (mono _ (F.compose to-X A.q x ∙ e)))

  module Cover = R43Coordinates.Over.With f to-X small large onto Ground.cover
    Ground.test₅₅ Ground.marks high τ ι boundary₁ boundary₂ using (first-cover; second-cover)

module Normal = R43Solution.Over f to-X small large τ ι boundary₁ boundary₂ using (Form; reduce; α; β)
open Normal public using (Form; α; β)
abstract
  reduce : (a : fst (H W 53)) (b : fst (H W 54)) → expression {W} a b ≡ 0ₕ∙ 60 →
    T.∥ Form a b ∥₁
  reduce a b e = Normal.reduce a b e (Cover.first-cover a) (Cover.second-cover b)
