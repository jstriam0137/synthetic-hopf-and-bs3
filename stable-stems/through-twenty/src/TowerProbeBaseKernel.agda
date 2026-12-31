{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TowerProbeBaseKernel where

-- Of the three equations on the base, only the degree-55 integral
-- equation contributes through degree 59. Its reduction has a single
-- possible degree-59 operation because Sq¹ vanishes on an integral class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (fiberProjIso; _×_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import HopfInvariantOne.Geometry.ConnectedCohomology using (module Pullback)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open import SteenrodCoefficient using (module Window)
open import BinarySubspace using (has; add)
open import TowerProbe using (G)
open import TowerProbeFibres using (p)
open import TowerProbeEquations using (Integral; target; module I; module C)
import BinaryLineKernel
import TowerProbeRange
import StableFiberPullback
import StableReduction
import SingleEMBasis
open ST using (∣_∣₂)
open IsGroupHom

private
  module W = Window 54 4 using (all; on-point; point; u)
  module R = StableReduction.At 53 59 (48 , refl) (48 , refl) using (generates)
  module F = SingleEMBasis.Window 54 4 (50 , refl) using (generate)
  pull : {X Y : Pointed₀} (d : ℕ) → X →∙ Y → AbGroupHom (H Y d) (H X d)
  pull = coHomHom∙ {G = ℤ/2}
  pr : target →∙ I.Z
  pr = fst , refl
  pair = typ (K 64) × typ (K 64)

  abstract
    high : isConnected 65 pair
    high = connected-sigma {A = typ (K 64)} {B = λ _ → typ (K 64)} 65 (isConnectedEM 64) (λ _ → isConnectedEM 64)

    bound : isConnected 56 (typ target)
    bound = connected-sigma {A = typ I.Z} {B = λ _ → pair} 56 (isConnectedKn 54) (λ _ → isConnectedSubtr 56 9 high)

    clear₅₃ : isProp (fst (H target 53))
    clear₅₃ = isContr→isProp (SingleEMBasis.below target 53 (isConnectedSubtr 55 1 bound))

    clear₅₄ : isProp (fst (H target 54))
    clear₅₄ = isContr→isProp (SingleEMBasis.below target 54 bound)

    connected : isConnectedFun 61 (fst pr)
    connected x = isConnectedRetractFromIso 61 (invIso (fiberProjIso _ (λ _ → pair) x))
      (isConnectedSubtr 61 4 high)

  module P = Pullback ℤ/2 59 pr connected using (cohomology-equivalence)
  a = SqRed⁺ 55 4 ∣ I.s ∣₂
  module L = BinaryLineKernel.At (H I.Z 59) (At.red-two I.Z 59) a using (line)
  r = pull 59 I.s

  abstract
    first : fst r (W.point (3 ∷ 1 ∷ [])) ≡ 0ₕ∙ 59
    first = cong (fst r) (sym (W.on-point (3 ∷ 1 ∷ []) refl) ∙ transportRefl (SqRed⁺ 56 3 (SqRed⁺ 55 1 W.u)))
      ∙ SqRed⁺-natural 56 3 I.s (SqRed⁺ 55 1 W.u)
      ∙ cong (SqRed⁺ 56 3) (I.gap _) ∙ pres1 (snd (SqRed⁺Hom {A = I.Z} 56 3))

    second : fst r (W.point (4 ∷ [])) ≡ a
    second = cong (fst r) (sym (W.on-point (4 ∷ []) refl) ∙ transportRefl (SqRed⁺ 55 4 W.u))
      ∙ SqRed⁺-natural 55 4 I.s W.u
      ∙ cong (SqRed⁺ 55 4) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl))

    image : (z : fst (H (K 55) 59)) → has L.line (fst r z)
    image = W.all F.generate (λ x → has L.line (fst r x)) (λ _ → T.squash₁)
      (T.∣ inl (pres1 (snd r)) ∣₁)
      (λ x y a b → subst (has L.line) (sym (pres· (snd r) x y)) (add L.line _ _ a b))
      (T.∣ inl first ∣₁ , T.∣ inr second ∣₁ , tt)

    integral : (z : fst (H I.Z 59)) → has L.line z
    integral z = T.rec T.squash₁ (λ { (v , t) → subst (has L.line) t (image v) }) (R.generates z)

module From (c : Integral) where
  open TowerProbeEquations.From (fst c)
  private
    module A = StableFiberPullback.At 40 f TowerProbeRange.source (isConnectedSubtr 43 13 bound) ℤ/2
      using (module Range; connected)
    module A₅₂ = A.Range 52 (29 , refl) using (low)
    module A₅₃ = A.Range 53 (28 , refl) using (low; mono)
    module A₅₄ = A.Range 54 (27 , refl) using (mono)
    module A₅₉ = A.Range 59 (22 , refl) using (from-target)
    module Step (d : ℕ) (b : 2 + d ≤ 62) where
      E = fst (TowerProbeRange.In.e d b)
      abstract
        path : (z : fst (H G d)) → fst (pull d p₀) (fst E z) ≡ fst (pull d to-G) z
        path = Functor.compose ℤ/2 d p₀ p

        cancel : (x y : fst (H G d)) → fst E x ≡ fst E y → x ≡ y
        cancel x y h = sym (retEq E x) ∙ cong (invEq E) h ∙ retEq E y

        onto : isSurjective (pull d p₀) → isSurjective (pull d to-G)
        onto e z = T.map (λ { (v , t) → invEq E v ,
          sym (path (invEq E v)) ∙ cong (fst (pull d p₀)) (secEq E v) ∙ t }) (e z)

        mono : isInjective (pull d p₀) → isInjective (pull d to-G)
        mono e z h = cancel z (0ₕ∙ d) (e _ (path z ∙ h) ∙ sym (pres1 (snd (pull d p))))

    module N = Step 59 (1 , refl) using (cancel; path)
    module C₅₉ = BinaryLineKernel.At (H G 59) (At.red-two G 59) (SqRed⁺ 55 4 C.h) using (line)

    abstract
      value : fst (pull 59 equations) (fst (pull 59 pr) a) ≡ SqRed⁺ 55 4 C.h
      value = Functor.compose ℤ/2 59 equations pr a
        ∙ SqRed⁺-natural 55 4 (pr ∘∙ equations) ∣ I.s ∣₂
        ∙ cong (SqRed⁺ 55 4) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl) ∙ snd c)

      image₀ : (x : fst (H I.Z 59)) → has C₅₉.line (fst (pull 59 equations) (fst (pull 59 pr) x))
      image₀ x = T.rec T.squash₁ (λ where
        (inl z) → T.∣ inl (cong (fst (pull 59 equations)) (cong (fst (pull 59 pr)) z ∙ pres1 (snd (pull 59 pr)))
          ∙ pres1 (snd (pull 59 equations))) ∣₁
        (inr z) → T.∣ inr (cong (λ y → fst (pull 59 equations) (fst (pull 59 pr) y)) z ∙ value) ∣₁)
        (integral x)

      image₁ : (x : fst (H target 59)) → has C₅₉.line (fst (pull 59 equations) x)
      image₁ x = subst (λ u → has C₅₉.line (fst (pull 59 equations) u))
        (secEq (fst P.cohomology-equivalence) x) (image₀ (invEq (fst P.cohomology-equivalence) x))

  source : isConnected 42 (typ U)
  source = A.connected

  abstract
    onto52 : isSurjective (pull 52 to-G)
    onto52 = Step.onto 52 (8 , refl) (A₅₂.low clear₅₃)

    onto53 : isSurjective (pull 53 to-G)
    onto53 = Step.onto 53 (7 , refl) (A₅₃.low clear₅₄)

    mono53 : isInjective (pull 53 to-G)
    mono53 = Step.mono 53 (7 , refl) (A₅₃.mono clear₅₃)

    mono54 : isInjective (pull 54 to-G)
    mono54 = Step.mono 54 (6 , refl) (A₅₄.mono clear₅₄)

    detect : (z : fst (H G 59)) → coHomFun∙ 59 to-G z ≡ 0ₕ∙ 59 →
      T.∥ (z ≡ 0ₕ∙ 59) ⊎ (z ≡ SqRed⁺ 55 4 C.h) ∥₁
    detect z e = T.rec T.squash₁ (λ { (x , t) → subst (has C₅₉.line)
      (N.cancel _ z (Functor.compose ℤ/2 59 p equations x ∙ t)) (image₁ x) })
      (A₅₉.from-target _ (N.path z ∙ e))
