{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeMeasurement where

-- The marked character descends through the equations and still
-- annihilates all Bocksteins. It is defined on the actual probe U.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Nat using (_+_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)

private module ProbeBefore where
  -- The two summands read both rows on the integral coordinate as
  -- one. Their sum therefore vanishes on the target. The marked
  -- degree-63 class is detected by the second summand alone.
  open IsGroupHom

  open import TowerProbeEquations using (target; module I; module C; module From)
  open import ProbeTargetWords using (s₈; s₆₂)
  open import ProbeAxesValues using (u₅₁; module Second; projective-zero)
  open import TowerProbe using (G; P; ip; iv; a)
  open import BinarySubspace using (Subspace; has; kernelOf)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  open import TowerProbeCalculus using (module With; module W; weight)
  open import SteenrodCoefficient using (module B)
  import ProbeEquationReadings as E
  import TowerProbeLines as A

  module Test (data-map : Σ[ χ ∈ W.Test ] W.Acts χ weight) where
    module V = With data-map using (direct; read831; χv)
    module N = Functor ℤ/2 63
    χ₀ : AbGroupHom (H G 63) Scalars
    χ₀ = addGroupHom (H G 63) Scalars (compGroupHom (coHomHom∙ 63 ip) A.χ)
      (compGroupHom (coHomHom∙ 63 iv) V.χv)
    private
      module S = AbGroupStr (snd (H (K 51) 63))
      a₁ = SqRed⁺ 54 6 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u₅₁))
      a₂ = SqRed⁺ 52 8 (SqRed⁺ 51 1 u₅₁)
      b : fst (H (K 51) 60) → fst (H (K 51) 63)
      b x = SqRed⁺ 61 2 (SqRed⁺ 60 1 x)

      abstract
        value : fst V.χv (b a₁ S.+ b a₂) ≡ true
        value = pres· (snd V.χv) (b a₁) (b a₂) ∙ cong₂ B._+_
          (V.direct 10 (2 ∷ 1 ∷ 6 ∷ 2 ∷ 1 ∷ []) (b a₁)
            (W.A.R.word-agrees 51 (2 ∷ 1 ∷ 6 ∷ 2 ∷ 1 ∷ []) u₅₁) tt)
          (V.direct 10 (2 ∷ 1 ∷ 8 ∷ 1 ∷ []) (b a₂)
            (W.A.R.word-agrees 51 (2 ∷ 1 ∷ 8 ∷ 1 ∷ []) u₅₁) tt)

        real : fst V.χv (coHomFun∙ 63 iv C.a) ≡ true
        real = cong (fst V.χv)
          (SqRed⁺-natural 61 2 iv (SqRed⁺ 60 1 C.m)
            ∙ cong (SqRed⁺ 61 2) (SqRed⁺-natural 60 1 iv C.m
              ∙ cong (SqRed⁺ 60 1) (Second.A.main ∙ Second.main)
              ∙ pres· (snd (SqRed⁺Hom {A = K 51} 60 1)) a₁ a₂)
            ∙ pres· (snd (SqRed⁺Hom {A = K 51} 61 2)) (SqRed⁺ 60 1 a₁) (SqRed⁺ 60 1 a₂))
          ∙ value

        complex : fst A.χ (coHomFun∙ 63 ip C.a) ≡ false
        complex = cong (fst A.χ)
          (SqRed⁺-natural 61 2 ip (SqRed⁺ 60 1 C.m)
            ∙ cong (SqRed⁺ 61 2) (SqRed⁺-natural 60 1 ip C.m
              ∙ cong (SqRed⁺ 60 1) projective-zero ∙ pres1 (snd (SqRed⁺Hom {A = P} 60 1)))
            ∙ pres1 (snd (SqRed⁺Hom {A = P} 61 2))) ∙ pres1 (snd A.χ)

    abstract
      marked : fst χ₀ C.a ≡ true
      marked = cong₂ B._+_ complex real

    module Over (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
      module L = E.On c e using (p62; p8; v62; v8)
      u = From.equations c

      absent : Subspace (H target 63)
      absent = kernelOf {V = Scalars} (compGroupHom (coHomHom∙ 63 u) χ₀)

      abstract
        row₈ : has absent s₈
        row₈ = cong₂ B._+_
          (cong (fst A.χ) (N.compose ip u s₈ ∙ L.p8) ∙ A.observe84)
          (cong (fst V.χv) (N.compose iv u s₈ ∙ L.v8) ∙ V.read831)

        row₆₂ : has absent s₆₂
        row₆₂ = cong₂ B._+_
          (cong (fst A.χ) (N.compose ip u s₆₂ ∙ L.p62) ∙ A.observe624)
          (cong (fst V.χv) (N.compose iv u s₆₂ ∙ L.v62)
            ∙ V.direct 10 (6 ∷ 2 ∷ 3 ∷ 1 ∷ []) (SqRed⁺ 57 6 (SqRed⁺ 55 2 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u₅₁))))
              (W.A.R.word-agrees 51 (6 ∷ 2 ∷ 3 ∷ 1 ∷ []) u₅₁) tt)

open IsGroupHom

open import TowerProbeEquations using (target; module I; module C)
open import TowerProbe using (G; P; ip; iv; a)
open import TowerProbeFibres using (V′; U₀; p; j)
open import ProbeHighRestriction using (iₚ; iᵥ)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import SteenrodCoefficient using (module B)
open import TowerProbeCalculus using (module W; weight)
import ProbeCharacters as D
import TowerProbeLines as A
import TowerProbeSecond as V
import TowerProbeFibreReadings as F
import ProbeBlend as Mix
import SingleEMBasis

import ProbeHighRestriction
import ProbeTargetSpan
import SurjectiveHomFactor

private
  module N = Functor ℤ/2 63
  module Tested = ProbeBefore.Test (W.extend (SingleEMBasis.Window.extend 50 12 (38 , refl)) weight)
    using (module Over; marked)
  χ = Mix.χ

abstract
  first-v : (x : fst (H V′ 62)) → fst D.χ (SqRed⁺ 62 1 x) ≡ false
  first-v x = T.rec (B.is-set _ _) (λ { (z , p) →
    cong (fst D.χ) (cong (SqRed⁺ 62 1) (sym p) ∙ sym (SqRed⁺-natural 62 1 j z))
     ∙ Mix.restrict (SqRed⁺ 62 1 z) ∙ V.first z }) (F.pull62 x)

  first : (x : fst (H U₀ 62)) → fst χ (SqRed⁺ 62 1 x) ≡ false
  first x = cong₂ B._+_
    (cong (fst A.χ) (SqRed⁺-natural 62 1 iₚ x
      ∙ cong (SqRed⁺ 62 1) (A.gap62 (coHomFun∙ 62 iₚ x)) ∙ pres1 (snd (SqRed⁺Hom {A = P} 62 1))) ∙ pres1 (snd A.χ))
    (cong (fst D.χ) (SqRed⁺-natural 62 1 iᵥ x) ∙ first-v (coHomFun∙ 62 iᵥ x))

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  private module T₀ = Tested.Over c e using (absent; row₆₂; row₈)
  module High = ProbeHighRestriction.Over c e
    using (module N; U; equations; f; pull59; pull62; pull63; p₀; to-G)
  open High public using (U; p₀; to-G; pull59)
  private
    abstract
      vanishes : (y : fst (H target 63)) → fst χ (coHomFun∙ 63 High.f y) ≡ false
      vanishes y = cong (fst χ) (sym (N.compose p High.equations y))
        ∙ Mix.blend (coHomFun∙ 63 High.equations y)
        ∙ ProbeTargetSpan.span63 T₀.absent T₀.row₆₂ T₀.row₈ y

      kernel : (z : fst (H U₀ 63)) → coHomFun∙ 63 p₀ z ≡ 0ₕ∙ 63 → fst χ z ≡ false
      kernel z t = T.rec (B.is-set _ _) (λ { (v , q) → cong (fst χ) (sym q) ∙ vanishes v })
        (High.N.from-target z t)

    module Out = SurjectiveHomFactor.Along (coHomHom∙ 63 p₀) χ High.pull63 kernel using (agrees; factor)

  character : AbGroupHom (H U 63) Scalars
  character = Out.factor
  abstract
    reads : (z : fst (H G 63)) → fst character (coHomFun∙ 63 to-G z) ≡ fst Mix.χ₀ z
    reads z = cong (fst character) (sym (N.compose p₀ p z))
      ∙ Out.agrees (coHomFun∙ 63 p z) ∙ Mix.blend z

    marked : fst character (coHomFun∙ 63 to-G C.a) ≡ true
    marked = reads C.a ∙ Tested.marked

    bockstein : (z : fst (H U 62)) → fst character (SqRed⁺ 62 1 z) ≡ false
    bockstein z = T.rec (B.is-set _ _) (λ { (x , q) →
      cong (fst character) (cong (SqRed⁺ 62 1) (sym q) ∙ sym (SqRed⁺-natural 62 1 p₀ x))
        ∙ Out.agrees (SqRed⁺ 62 1 x) ∙ first x }) (High.pull62 z)

    fourth : (z : fst (H G 59)) → fst character (SqRed⁺ 59 4 (coHomFun∙ 59 to-G z)) ≡
      fst A.χp (coHomFun∙ 59 ip z) B.+ fst V.χv′ (coHomFun∙ 59 iv z)
    fourth z = cong (fst character) (sym (SqRed⁺-natural 59 4 to-G z))
      ∙ reads (SqRed⁺ 59 4 z)
      ∙ cong₂ B._+_ (cong (fst A.χ) (SqRed⁺-natural 59 4 ip z))
        (cong (fst V.χv) (SqRed⁺-natural 59 4 iv z))
